const databaseName='deductrium-guide';
let opening,connection,revision,writing,lastSaved;
function db(){
  return opening??=new Promise((resolve,reject)=>{
    const r=indexedDB.open(databaseName,1);
    r.onupgradeneeded=()=>r.result.createObjectStore('data');
    r.onsuccess=()=>resolve(connection=r.result);r.onerror=()=>reject(r.error);
  });
}
const token=()=>Array.from(crypto.getRandomValues(new Uint32Array(4))).join('-');
const conflict='另一个页面已保存了新进度。请先导出本页的完整备份，再刷新。';

// Read the revision and publish the next one in a single IndexedDB transaction.
// Existing records without a revision start at zero. Revision IDs stay local.
async function transact(record){
  const database=await db();
  const serialized=record&&JSON.stringify(record);
  if(record&&serialized===lastSaved)return;
  const next=record?token():null;
  if(next)writing=next;
  return new Promise((resolve,reject)=>{
    const tx=database.transaction('data','readwrite'),data=tx.objectStore('data');
    const head=data.get('revision'),pending=data.openCursor(IDBKeyRange.bound('exit/','exit0',false,true));
    let value,version,error;
    head.onsuccess=()=>{version=head.result??0};
    pending.onsuccess=()=>{
      const cursor=pending.result;
      if(cursor){
        const backup=cursor.value;
        // A late write from a stale tab must never replace newer work.
        if(version===backup.base||version===backup.writing){
          version=backup.id;
          data.put(backup.record,'current');data.put(version,'revision');
        }
        cursor.delete();cursor.continue();return;
      }
      if(!record){
        const read=data.get('current');
        read.onsuccess=()=>{value=read.result};
      }else if(version!==revision){
        error=new Error(conflict);
      }else{
        data.put(record,'current');data.put(version=next,'revision');
      }
    };
    tx.oncomplete=()=>{
      if(error){reject(error);return}
      revision=version;lastSaved=serialized??JSON.stringify(value);
      resolve(value);
    };
    tx.onabort=()=>reject(tx.error||Error('本地写入中断'));
  }).finally(()=>{if(next)writing=null});
}
export function loadBook(){return transact()}
export function storeBook(record){return transact(structuredClone(record))}

// Navigation can discard postMessage replies and database callbacks. Queue one
// self-contained write before returning to the browser. The next transaction
// checks its parent revision, including a save already in flight in this tab.
export function saveOnExit(record){
  if(!connection||revision===undefined||(!writing&&JSON.stringify(record)===lastSaved))return;
  const tx=connection.transaction('data','readwrite');
  const id=token();
  tx.objectStore('data').put({id,base:revision,writing,record},'exit/'+id);
  tx.commit?.();
}
