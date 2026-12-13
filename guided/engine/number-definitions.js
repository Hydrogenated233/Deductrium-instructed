// 只替换课程定义。推理、替换、量词检查及录制规则均沿用工作台。
export function defineNumbers(rules,verbs){
    verbs.push("Rising");
    const formulas={
        "dQ2R": "⊢Vx:(x@Q>Q2R(x)={a@Q|a<=x&~a=x})",
        "dR*1": "⊢Vx:Vy:(x@R>y@R>x>=0r>y>=0r>x*y={z@Q|(~0q<=z|Em:En:(m@x&n@y&0q<=m&0q<=n&~m*n<=z))})",
        "dR/1": "⊢Vx:Vy:(x@R>y@R>0q@x>y/x=y*{z@Q|(z<=0q|Em:(m@Q\\x&~m<=0q&~z*m>=1q))})",
        "dR/2": "⊢Vx:Vy:(x@R>y@R>~y=0r>x/(0r-y)=0r-x/y)",
        "dRising": "⊢Vl:(Rising(l)<>(l<NXQ&Vu:Vv:Va:Vb:(((u,a)@l&(v,b)@l&u<=v)>a<=b)))",
        "dCauchy2R": "⊢Vl:((Cauchy(l)&Rising(l))>Cauchy2R(l)={q@Q|En:(n@N&Ey:(y@Q&(n,y)@l&~q>=y))})"
    };
    for(const [name,formula] of Object.entries(formulas)){
        rules[name]=[formula,"集合符号定义",null];
    }
}
