import {denom,den} from './fractions.mjs';
import {representatives} from './operations.mjs';

const cube=x=>'('+x+'*'+x+'*'+x+')';
const four=x=>'2*(2*'+x+')';

function descent(p){
    const two=()=>p.ax('.2@N');
    const pos=()=>p.rw(p.sym(p.ax('d2')),p.spec(p.ax('apn3'),'1'));
    const mul=(x,y)=>p.use('<<.*@N',x,y);
    const third=x=>mul(mul(x,x),x);
    const assoc=(x,y,z)=>p.use('<<<.*a',x,y,z);
    const twice=eq=>p.use('.=r*',p.refl('2'),eq);
    p.lemma('bCubeEven','立方是偶数，底数也是偶数',
        '已知 a³=2t。两边乘 a 得到 (a²)²=2(ta)。二是素数，所以二整除 a²，进而整除 a。',
        ['a@N','t@N','a*a*a=2*t'],'Ec:(c@N&2*c=a)',(na,nt,eq)=>{
            const h=two(),aa=mul(na,na),ta=mul(nt,na);
            const rule=p.spec(p.ax('vv>>>>bPrSquare','h','a'),'2');
            const prime=p.ax('bIrrPrimeTwo');
            const div=p.spec(p.ax('d/|'),'2');
            const fourth=p.trans(p.sym(assoc(aa,na,na)),p.use('.=r*',eq,p.refl('a')),assoc(h,nt,na));
            const witness=p.exists('z','z@N&2*z=(a*a)*(a*a)','t*a',p.and(ta,p.sym(fourth)));
            const high=p.back(p.mp(p.spec(div,'(a*a)*(a*a)'),h,mul(aa,aa)),witness);
            const square=p.mp(p.spec(rule,'a*a'),h,prime,aa,high);
            const base=p.mp(p.spec(rule,'a'),h,prime,na,square);
            return p.step('.Ecn',[p.to(p.mp(p.spec(div,'a'),h,na),base)],'c');
        });
    p.lemma('bCubeDouble','把乘积里的二移到最外面',
        '先把 a 与 2 结合，再用交换律得到 (2a)b，最后写成 2(ab)。',
        ['$a@N','$b@N'],'$a*(2*$b)=2*($a*$b)',(na,nb)=>p.trans(
            p.sym(assoc(na,two(),nb)),p.use('.=r*',p.use('<<.*s',na,two()),p.refl('$b')),assoc(two(),na,nb)));
    const half='u@N&2*u=a&'+four(cube('u'))+'=t';
    p.lemma('bCubeHalf','从 a³=2t 得到 t=4c³',
        '写 a=2c。将 (2c)³ 的三个因子 2 依次移到外面，再从两边约去一个 2，余下 4c³=t。',
        ['a@N','t@N','a*a*a=2*t'],'Eu:('+half+')',(na,nt,eq)=>{
            const h=two(),nonzero=pos();
            return p.take(p.use('bCubeEven',na,nt,eq),'c',entry=>{
                const [nc,factor]=p.split(entry,2),cc=mul(nc,nc),pair=mul(h,nc);
                const square=p.trans(assoc(h,nc,pair),twice(p.use('bCubeDouble',nc,nc)));
                const expand=p.trans(p.use('.=r*',square,p.refl('2*c')),assoc(h,mul(h,cc),pair),
                    twice(assoc(h,cc,pair)),twice(twice(p.use('bCubeDouble',cc,nc))));
                const same=p.trans(p.sym(expand),p.rw(p.sym(factor),eq));
                const reduced=p.use('bPrCancel',mul(h,mul(h,third(nc))),nt,h,nonzero,same);
                return p.exists('u',half,'c',p.and(nc,factor,reduced));
            });
        });
    p.lemma('bCubeSmaller','正分母减半后仍为正且严格变小',
        '若 d=0，便有 n=2d=0。既然 d 非零，给 d 加上 d 就会严格增大，和恰好等于 n。',
        ['~n=0','d@N','2*d=n'],'~d=0&~n<=d',(nz,nd,eq)=>{
            const nonzero=p.contra('d=0',empty=>[p.trans(p.sym(p.rw(empty,eq)),p.ax('.2*0')),nz]);
            const sum=p.trans(p.sym(p.rw(p.use('bPrUnit',nd),p.use('<<d*2',nd,p.ax('.1@N')))),
                p.use('.=r*',p.refl('d'),p.sym(p.ax('d2'))),p.use('<<.*s',nd,two()),eq);
            return p.and(nonzero,p.rw(sum,p.use('bPrLess',nd,nd,nonzero)));
        });
    const equation=(a,n)=>cube(a)+'='+four(cube(n));
    const no=n=>'Va:((a@N&~'+n+'=0)>~'+equation('a',n)+')';
    const below=n=>'Vt:((t@N&~'+n+'<=t)>('+no('t')+'))';
    p.lemma('bCubeStep','把 a³=4n³ 的反例缩小一半',
        '先取 t=2n³，得到 a=2c 和 4c³=2n³。约去 2 后有 n³=2c³。再对 n 用同一引理，得到 n=2d 和 c³=4d³。分母 d 满足 0<d<n，归纳假设恰好排除了这个等式。',
        ['n@N',below('n')],no('n'),(nn,ih)=>{
            const halve=p.ax('vv>>>bCubeHalf','a','t');
            const smaller=p.ax('vv>>>bCubeSmaller','n','d');
            const h=two(),nonzero=pos(),nnn=third(nn);
            return p.all('a',()=>p.assume('a@N&~n=0',data=>p.contra(equation('a','n'),eq=>{
                const halves=p.mp(p.spec(halve,'a','2*(n*n*n)'),p.left(data),mul(h,nnn),eq);
                const denied=p.take(halves,'c',entry=>{
                    const nc=p.left(p.left(entry)),ccc=third(nc);
                    const reduced=p.use('bPrCancel',mul(h,ccc),nnn,h,nonzero,p.right(entry));
                    const next=p.mp(p.spec(halve,'n','c*c*c'),nn,ccc,p.sym(reduced));
                    return p.take(next,'d',second=>{
                        const [nd,factor,same]=p.split(second,3);
                        const [nz,less]=p.split(p.mp(p.spec(smaller,'n','d'),p.right(data),nd,factor),2);
                        const at=p.mp(p.spec(ih,'d'),p.and(nd,less));
                        const excluded=p.mp(p.spec(at,'c'),p.and(nc,nz));
                        return p.step('.m',[p.sym(same),excluded],'~'+equation('a','n'));
                    });
                });
                return [eq,denied];
            })));
        });
    p.lemma('bCubeNatural','对正分母作强归纳',
        '对界 k 归纳，排除所有分母小于 k 的反例。界从 x 增到 S(x) 时，只需补证分母为 x 的情形。最后把界取为 n，再用一次下降引理。',
        [],'Vn:(n@N>('+no('n')+'))',()=>{
            const step=p.ax('v>>bCubeStep','n');
            const base=p.all('t',()=>p.assume('t@N&~0<=t',data=>
                p.step('.m',[p.use('bPrZero',p.left(data)),p.right(data)],no('t'))));
            const next=p.all('x',()=>p.assume('x@N',nx=>p.assume(below('x'),ih=>{
                const at=p.mp(p.spec(step,'x'),nx,ih);
                return p.all('t',()=>p.assume('t@N&~S(x)<=t',data=>{
                    const [nt,lt]=p.split(data,2);
                    return p.cases('x<=t',le=>p.rw(p.use('bPrNext',nx,nt,le,lt),at),
                        less=>p.mp(p.spec(ih,'t'),p.and(nt,less)));
                }));
            })));
            const all=p.mp(p.ax('apn5',below('k'),'k'),base,next);
            return p.all('n',()=>p.assume('n@N',nn=>p.mp(p.spec(step,'n'),nn,p.mp(p.spec(all,'n'),nn))));
        });
}

export function exercise2812(p){
    descent(p);
    const mul=(x,y)=>p.use('bZmul',x,y);
    const product=(x,y)=>p.use('<<.*@N',x,y);
    const times=(x,y)=>p.use('.=r*',x,y);
    const square=eq=>times(eq,eq);
    const embed=x=>'Z(('+x+',0))';
    const squared=x=>'('+x+'*'+x+')';
    const whole='a*a*a=+2*(b*b*b)';
    p.lemma('bCubeSquare','把整数乘积的平方拆开',
        '将 (ab)(ab) 写成 ((ab)a)b，交换中间的 b 和 a，再把末尾两个 b 合在一起。',
        ['$a@Z','$b@Z'],'($a*$b)*($a*$b)=($a*$a)*($b*$b)',(a,b)=>p.trans(
            p.sym(p.use('bZassoc',mul(a,b),a,b)),
            times(p.use('bZswap',a,b,a),p.refl('$b')),
            p.use('bZassoc',mul(a,a),b,b)));
    const lift='k@N&z*z='+embed('k')+'&'+squared(cube('z'))+'='+embed(cube('k'));
    p.lemma('bCubeLift','用一个自然数同时表示 z² 和 z⁶',
        '取自然数 j 使 z² 由 (j²,0) 代表。令 k=j²，则 (z³)²=(z²)³ 由 (k³,0) 代表。这样无需区分 z 的正负。',
        ['z@Z'],'Ek:('+lift+')',z=>{
            const zz=mul(z,z),expand=p.use('bCubeSquare',zz,z);
            const base=p.use('bIrrAbs',z);
            return p.take(base,'j',entry=>{
                const [nj,eq]=p.split(entry,2),nk=product(nj,nj);
                const fourth=p.trans(square(eq),p.use('bIrrProd',nk,nk));
                const sixth=p.trans(expand,times(fourth,eq),p.use('bIrrProd',product(nk,nk),nk));
                return p.exists('k',lift,'j*j',p.and(nk,eq,sixth));
            });
        });
    const embedded=embed(cube('m'))+'='+embed('2')+'*('+embed('2')+'*'+embed(cube('n'))+')';
    p.lemma('bCubeEmbedded','读出自然数方程 m³=4n³',
        '先把两次乘二都移入整数代表的第一坐标。若 n=0，则 (n,0) 代表整数零，违背分母平方非零的条件。故可用正分母的下降结论。',
        ['m@N','n@N','~Z((n,0))=+0'],'~'+embedded,(nm,nn,nz)=>{
            const nonzero=p.contra('n=0',empty=>[p.sym(p.ax('dZ0')),p.rw(empty,nz)]);
            const denied=p.mp(p.spec(p.mp(p.spec(p.ax('bCubeNatural'),'n'),nn),'m'),p.and(nm,nonzero));
            const two=p.ax('.2@N'),mmm=product(product(nm,nm),nm),nnn=product(product(nn,nn),nn);
            const twice=product(two,nnn);
            const right=p.trans(times(p.refl(embed('2')),p.use('bIrrProd',two,nnn)),p.use('bIrrProd',two,twice));
            return p.contra(embedded,eq=>[p.use('bIrrNat',mmm,product(two,twice),p.trans(eq,right)),denied]);
        });
    p.lemma('bCubeInteger','整数方程 a³=2b³ 没有非零分母的解',
        '两边平方。取自然数 m、n 分别代表 a²、b²，则左边是 m³，右边是 2·(2·n³)。由 b 非零知 b² 非零，正好能排除这个等式。',
        ['a@Z','b@Z','~b=+0'],'~'+whole,(a,b,nz)=>{
            const abs=p.ax('v>bCubeLift','z'),test=p.ax('vv>>>bCubeEmbedded','m','n');
            const top=p.mp(p.spec(abs,'a'),a),bottom=p.mp(p.spec(abs,'b'),b);
            const distinct=p.use('bZnz',b,b,nz,nz);
            const two=p.ax('.+2@Z'),bbb=mul(mul(b,b),b);
            const expanded=p.trans(p.use('bCubeSquare',two,bbb),p.use('bZassoc',two,two,mul(bbb,bbb)));
            return p.take(top,'m',first=>p.take(bottom,'n',second=>{
                const nm=p.left(p.left(first)),[nn,sq,sixth]=p.split(second,3);
                const no=p.mp(p.spec(test,'m','n'),nm,nn,p.rw(sq,distinct));
                return p.contra(whole,eq=>{
                    const same=p.trans(p.sym(p.right(first)),square(eq),p.rw(sixth,expanded));
                    return [p.rw(p.ax('dZ2'),same),no];
                });
            }));
        });
    const q='Q((a,b))';
    p.lemma('bCubeFraction','把分数的立方写成一个分数',
        '两次用分数乘法得到 (a/b)³=a³/b³。若它等于 2/1，交叉相乘便有 2b³=1·a³。约去因子一后与整数方程的结论矛盾。',
        ['a@Z','b@'+denom],'~'+cube(q)+'=2q',(a,base)=>{
            const [b,nz]=den(p,'b',base);
            const no=p.use('bCubeInteger',a,b,nz);
            const aa=mul(a,a),aaa=mul(aa,a),bb=p.use('bDenMul',base,base),bbb=p.use('bDenMul',bb,base);
            const first=p.use('bQpairMul',a,base,a,base);
            const rep=p.trans(times(first,p.refl(q)),p.use('bQpairMul',aa,bb,a,base));
            const test=p.use('bQeq',p.ax('.+2@Z'),p.ax('bDenOne'),aaa,bbb);
            const unit=p.use('bZoneMul',aaa);
            return p.contra(cube(q)+'=2q',eq=>{
                const same=p.trans(p.sym(p.ax('dQ2')),p.sym(eq),rep);
                return [p.sym(p.trans(p.to(test,same),unit)),no];
            });
        });
    return p.finish('二的立方根不是有理数',
        '若有理数 x 满足 x³=2q，取它的任一代表 a/b，就会得到刚刚排除的 (a/b)³=2q。',
        ()=>{
            const root='x@Q&x*x*x=2q';
            const no=p.ax('vv>>bCubeFraction','a','b');
            const all=p.all('x',()=>p.contra(root,entry=>{
                const denied=representatives(p,[p.left(entry)],rep=>{
                    const exclusion=p.mp(p.spec(no,rep.a,rep.b),rep.num,rep.valid);
                    return p.rw(rep.eq,exclusion);
                });
                return [p.right(entry),denied];
            }));
            return p.back(p.ax('.nEVn','x',root),all);
        });
}

export function exercise2813(p){
    const nat=n=>p.ax('.'+n+'@N');
    const gap=(n,k)=>p.rw(p.ax('.'+n+'+'+k),p.use('bPrLess',nat(n),nat(k),
        p.rw(p.sym(p.ax('d'+k)),p.spec(p.ax('apn3'),String(k-1)))));
    const next=(n,nx,le,ne)=>p.absurd((n+1)+'<='+nx.text.slice(0,-2),lt=>[
        p.sym(p.use('bPrNext',n?nat(n):p.ax('apn1'),nx,le,p.rw(p.ax('d'+(n+1)),lt,1))),ne]);
    p.lemma('bSevenOdd','七夹在两个相邻的偶数之间',
        '若 y≤3，则 2y≤6。否则 3≤y 且 y≠3，故 4≤y，给出 8≤2y。两种情形都排除了 2y=7。',
        ['y@N'],'~2*y=7',ny=>{
            const two=nat(2),three=nat(3),four=nat(4);
            const small=gap(6,1),large=gap(7,1);
            return p.contra('2*y=7',eq=>{
                const above=p.contra('y<=3',le=>[
                    p.rw(eq,p.rw(p.ax('.2*3'),p.use('bPrMono',ny,three,two,le))),small]);
                const lower=p.either(p.use('<<.<=|>=',three,ny),le=>le,
                    le=>p.step('.m',[le,above],'3<=y'));
                const different=p.contra('y=3',same=>[p.rw(p.sym(same),p.use('<.<=i',three),1),above]);
                const upper=p.use('bPrMono',four,ny,two,next(3,ny,lower,different));
                return [p.rw(eq,p.rw(p.ax('.2*4'),upper)),large];
            });
        });
    p.lemma('bSevenFactor','若 xy=7 且 x≠1，则 x≥3',
        '若 x=0，则 xy=0。已知 x≠1，又已排除 2y=7，逐次越过 0、1、2 就得到 3≤x。',
        ['x@N','y@N','x*y=7','~x=1'],'3<=x',(nx,ny,eq,notOne)=>{
            const nz=p.rw(p.sym(p.ax('d7')),p.spec(p.ax('apn3'),'6'));
            const notZero=p.contra('x=0',empty=>[p.trans(p.sym(p.rw(empty,eq)),p.use('<.0*',ny)),nz]);
            const notTwo=p.contra('x=2',two=>[p.rw(two,eq),p.use('bSevenOdd',ny)]);
            const one=next(0,nx,p.use('bPrZero',nx),notZero);
            return next(2,nx,next(1,nx,one,notOne),notTwo);
        });
    p.lemma('bSevenPrime','七是素数',
        '假设 xy=7 且 x 既不等于 1 也不等于 7。若 y=1 就有 x=7，故两个因子都至少是 3，积至少是 9。',
        [],'Prime(7)',()=>{
            const other='x@N&~x=1&~x=7&Ey:(y@N&x*y=7)';
            const three=nat(3),large=gap(7,2);
            const factor=p.step('v.Vcn',[p.ax('vv>>>>bSevenFactor','x','y')],'t');
            const all=p.all('x',()=>p.contra(other,entry=>{
                const [nx,notOne,notSeven,exists]=p.split(entry,4);
                const lower=p.take(exists,'y',fact=>{
                    const [ny,eq]=p.split(fact,2);
                    const different=p.contra('y=1',unit=>[
                        p.trans(p.sym(p.use('bPrUnit',nx)),p.rw(unit,eq)),notSeven]);
                    const x=p.mp(p.spec(factor,'x','y'),nx,ny,eq,notOne);
                    const y=p.mp(p.spec(factor,'y','x'),ny,nx,p.trans(p.use('<<.*s',ny,nx),eq),different);
                    const first=p.use('bPrMono',three,ny,three,y);
                    const last=p.rw(p.use('<<.*s',ny,three),p.use('bPrMono',three,nx,ny,x));
                    const whole=p.rw(eq,p.rw(p.use('<<.*s',ny,nx),last));
                    return p.use('.<=t',nat(9),p.use('<<.*@N',three,ny),nat(7),p.rw(p.ax('.3*3'),first),whole);
                });
                return [lower,large];
            }));
            return p.back(p.spec(p.ax('dPrime'),'7'),p.and(nat(7),p.back(p.ax('.nEVn','x',other),all)));
        });
    return p.finish('七的平方根不是有理数',
        '由 2+5=7 得到 7≥2。把素数平方根定理中的 p 换成 7，再用 +7 和 7q 的定义写回题面。',
        ()=>{
            const root='x@Q&x*x=7q';
            const bound=p.back(p.ax('d>=','7','2'),p.rw(p.ax('.2+5'),p.use('<<.<=+',nat(2),nat(5))));
            const rule=p.spec(p.ax('bIrrRat'),'7'),data=p.and(nat(7),p.ax('bSevenPrime'),bound);
            const all=p.all('x',()=>p.contra(root,entry=>{
                const no=p.mp(p.spec(rule,'x'),p.and(data,p.left(entry)));
                return [p.right(entry),p.rw(p.sym(p.ax('dQ7')),p.rw(p.sym(p.ax('dZ7')),no))];
            }));
            return p.back(p.ax('.nEVn','x',root),all);
        });
}
