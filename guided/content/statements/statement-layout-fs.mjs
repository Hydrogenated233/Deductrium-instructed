const representatives=[
    'x1a@Z,x2a@Z\\{+0},x1b@Z,x2b@Z\\{+0},',
    'y1a@Z,y2a@Z\\{+0},y1b@Z,y2b@Z\\{+0},',
    'Q((x1a,x2a))=Q((x1b,x2b)),',
    'Q((y1a,y2a))=Q((y1b,y2b))'
];
export const formalStatementLayouts = {
    2791:[...representatives,'⊢ Q((x1a*y2a+x2a*y1a, x2a*y2a))','=Q((x1b*y2b+x2b*y1b, x2b*y2b))'],
    2796:[...representatives,'⊢ Q((x1a*y1a, x2a*y2a))','=Q((x1b*y1b, x2b*y2b))'],
    479: [
        "V$4:E$3:V$2:E$0:V$x:#nf($1,$z) >",
        "V$4:E$3:V$2:E$0:V$z:#rp(#nf($1,$z),$x,$z)"
    ],
    491: [
        "(E!x:Vy:~y@x)<>",
        "((Ex:Vy:~(y@x))&",
        "(Vx:Vz:(((Vy:~(y@x))&Vy:~(y@z)) > x=z)))"
    ],
    576: [
        "x1a@N,x2a@N,x1b@N,x2b@N,",
        "y1a@N,y2a@N,y1b@N,y2b@N,",
        "Z((x1a,x2a))=Z((x1b,x2b)),",
        "Z((y1a,y2a))=Z((y1b,y2b))",
        "⊢Z((x1a+y1a,x2a+y2a))=Z((x1b+y1b,x2b+y2b))"
    ],
    618: [
        "#rp(#nf($0,x),$1,{})>",
        "(Vx:(x@omega>(#rp(#nf($0,x),$1,x)>#rp(#nf($0,x),$1,xU{x})))",
        ">Vx:(x@omega>#rp(#nf($0,x),$1,x)))"
    ],
    1711: [
        "E!o:Vn:(n@o <>",
        "Vx:(({}@x & Vy:(y@x>yU{y}@x)) > n@x))"
    ],
    1732: [
        "Ex:Vz:(#nf($0,x) > z@x)",
        "⊢E!x:Vz:(z@x <> #nf($0,x))"
    ]
};
