function partitions(n,min,depth,used,desc,    l,start,end,all,a) {
    if (n==0) {
        all=""
        for(l=1;l<=depth;l++) {
            start=starts[l]
            end=ends[l]
            for(a=start;a<end;a++)
                all=all (all=="" ? "" : ",") a "-" (a+1)
            all=all "," start "-" end
        }
        printf "%s\t%s\n", desc, all
        return
    }
    for(l=min;l<=n;l++){
        starts[depth+1]=used
        ends[depth+1]=used+l-1
        partitions(n-l,l,depth+1,used+l,desc (desc=="" ? "" : "-") l)
    }
}
BEGIN {partitions(15,3,0,0,"")}
