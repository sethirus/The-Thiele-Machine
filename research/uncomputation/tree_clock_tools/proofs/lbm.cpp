// Lower bound on C(h,s) from the split at the last time a subtree is empty, before and after the root placement:
// LBM(h,s) = 1 + min( M(k,s,s-1,s-2)+M(k,s-1,s-2,s-2), M(k,s,s-2,s-2)+M(k,s-1,s-1,s-2) ), k = h-1.  usage: lbm h s0 s1
#include "../mid_core.h"
static int get(std::vector<std::pair<Board,int>>&v,Board b){ auto it=std::lower_bound(v.begin(),v.end(),std::make_pair(b,-1)); return (it!=v.end()&&it->first==b)?it->second:-1; }
int main(int argc,char**argv){ int h=atoi(argv[1]), s0=atoi(argv[2]), s1=atoi(argv[3]); int k=h-1; init(k);
  std::map<int,std::vector<std::pair<Board,int>>> D; for(int s=s0-2;s<=s1;s++) D[s]=bfs(s,0);
  auto M=[&](int a,int b,int c)->long{ long best=1L<<40; for(auto&p:D[a]) if((p.first&1)&&popcount(p.first)<=c){ int q=get(D[b],p.first); if(q>=0) best=std::min(best,(long)p.second+q);} return best; };
  for(int s=s0;s<=s1;s++){ long x=M(s,s-1,s-2)+M(s-1,s-2,s-2), y=M(s,s-2,s-2)+M(s-1,s-1,s-2); printf("h=%d s=%d LBM=%ld (%ld, %ld)\n",h,s,1+std::min(x,y),x+1,y+1); }
}
