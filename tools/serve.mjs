import {createServer} from 'node:http';
import {readFile} from 'node:fs/promises';
import {createReadStream} from 'node:fs';
import {stat} from 'node:fs/promises';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {spawn} from 'node:child_process';

const root=fileURLToPath(new URL('../guided/',import.meta.url)),args=process.argv.slice(2);
const port=Number(args.find(x=>/^\d+$/.test(x))||8765);
const url='http://127.0.0.1:'+port+'/';
const types={'.html':'text/html','.css':'text/css','.mjs':'text/javascript','.js':'text/javascript','.json':'application/json','.txt':'text/plain','.svg':'image/svg+xml','.ttf':'font/ttf'};
function openPage(){
  if(!args.includes('--open'))return;
  const browser=process.platform==='win32'?spawn('rundll32',['url.dll,FileProtocolHandler',url],{detached:true,windowsHide:true,stdio:'ignore'}):spawn(process.platform==='darwin'?'open':'xdg-open',[url],{detached:true,stdio:'ignore'});
  browser.on('error',()=>console.log('请在浏览器打开 '+url));browser.unref();
}
const server=createServer(async(req,res)=>{
  try{
    if(req.method!=='GET'&&req.method!=='HEAD'){res.writeHead(405);return res.end()}
    const requested=decodeURIComponent(new URL(req.url,url).pathname);
    const file=path.resolve(root,'.'+(requested==='/'?'/index.html':requested));
    const rel=path.relative(root,file);
    if(rel.startsWith('..')||path.isAbsolute(rel)){res.writeHead(404);return res.end()}
    const st=await stat(file);if(!st.isFile()){res.writeHead(404);return res.end()}
    res.writeHead(200,{'Content-Type':(types[path.extname(file)]||'application/octet-stream')+'; charset=utf-8','Content-Length':st.size,'Cache-Control':'no-cache','X-Content-Type-Options':'nosniff'});
    if(req.method==='HEAD')res.end();else createReadStream(file).on('error',()=>res.destroy()).pipe(res);
  }catch{res.writeHead(404);res.end()}
});
server.on('error',async err=>{
  if(err.code==='EADDRINUSE'){
    try{const r=await fetch(url);if(await r.text()===await readFile(path.join(root,'index.html'),'utf8')){console.log(url);openPage();return}}catch{}
    console.error('端口 '+port+' 已被占用。可运行 node tools/serve.mjs 8766 --open 使用另一端口。');
  }else console.error(err.message);
  process.exitCode=1;
});
server.listen(port,'127.0.0.1',()=>{console.log('Deductrium · '+url);openPage()});
