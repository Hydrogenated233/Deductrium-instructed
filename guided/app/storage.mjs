const databaseName='deductrium-guide';
let opening;
function db(){
  return opening??=new Promise((resolve,reject)=>{
    const r=indexedDB.open(databaseName,1);
    r.onupgradeneeded=()=>r.result.createObjectStore('data');
    r.onsuccess=()=>resolve(r.result);r.onerror=()=>reject(r.error);
  });
}
export async function loadBook(){
  const database=await db();return new Promise((resolve,reject)=>{
    const r=database.transaction('data').objectStore('data').get('current');
    r.onsuccess=()=>resolve(r.result);r.onerror=()=>reject(r.error);
  });
}
export async function storeBook(record){
  const database=await db();
  return new Promise((resolve,reject)=>{
    const tx=database.transaction('data','readwrite');tx.objectStore('data').put(record,'current');
    tx.oncomplete=resolve;tx.onabort=()=>reject(tx.error);tx.onerror=()=>reject(tx.error);
  });
}
