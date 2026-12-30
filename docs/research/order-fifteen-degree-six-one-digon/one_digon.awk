function cycles(remaining,minimum,desc,edges,first,    size,i,cycle) {
    if(remaining==0) {
        printf "%s%s\t%s\n", prefix, desc, edges
        return
    }
    for(size=minimum;size<=remaining;size++) {
        cycle=""
        for(i=first;i<first+size-1;i++)
            cycle=cycle "," i "-" (i+1)
        cycle=cycle "," first "-" (first+size-1)
        cycles(remaining-size,size,desc "-" size,edges cycle,first+size)
    }
}
function path(a,b,len,first,    line,pos,previous) {
    previous=a
    line=""
    for(pos=first;pos<first+len-1;pos++) {
        line=line "," (previous<pos ? previous "-" pos : pos "-" previous)
        previous=pos
    }
    return line "," (previous<b ? previous "-" b : b "-" previous)
}
BEGIN {
    for(a=2;a<=12;a++) for(b=a;b<=12;b++) for(c=b;a+b+c<=16;c++) {
        prefix="theta-"a"-"b"-"c
        edges=path(0,1,a,2) path(0,1,b,a+1) path(0,1,c,a+b)
        sub(/^,/,"",edges)
        used=a+b+c-1
        cycles(15-used,3,"",edges,used)
    }
    for(a=3;a<=12;a++) for(b=a;b<=12;b++) for(c=2;a+b+c<=16;c++) {
        prefix="barbell-"a"-"b"-"c
        edges=path(0,0,a,2) path(1,1,b,a+1) path(0,1,c,a+b)
        sub(/^,/,"",edges)
        used=a+b+c-1
        cycles(15-used,3,"",edges,used)
    }
}
