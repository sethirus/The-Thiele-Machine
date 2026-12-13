// Board distances are not convex in the room: counts boards Z with 2 d_{s+1}(Z) > d_s(Z) + d_{s+2}(Z). usage: bconv K s0 s1
#include "../mid_core.h"
static int get(std::vector<std::pair<Board,int>>&v,Board b){ auto it=std::lower_bound(v.begin(),v.end(),std::make_pair(b,-1)); return (it!=v.end()&&it->first==b)?it->second:-1; }
int main(int argc,char**argv){ int K=atoi(argv[1]),s0=atoi(argv[2]),s1=atoi(argv[3]); init(K);
  std::vector<std::vector<std::pair<Board,int>>> D; for(int s=s0;s<=s1;s++) D.push_back(bfs(s,0));
  for(int s=s0;s+2<=s1;s++){ auto&A=D[s-s0],&B=D[s-s0+1],&C=D[s-s0+2]; long n=0,bad=0; int worst=0; Board wb=0;
    for(auto&p:A){ int b=get(B,p.first), c=get(C,p.first); n++; int v=2*b-p.second-c; if(v>0){bad++; if(v>worst){worst=v;wb=p.first;}} }
    printf("K=%d rooms %d,%d,%d: %ld boards, %ld nonconvex, worst excess %d at %s\n",K,s,s+1,s+2,n,bad,worst,wb?name(wb).c_str():"-"); }
}
