// Condition (N2) of tree-clock.md at height K, with a = rho(K)+1 (this is gamma(K), the least clean room,
// except at heights 1, 5, 133, ... where the reach room jumps and gamma(K) = rho(K)):
// every board Z with one or two pennies has
//   d_a(Z) - d_{a+1}(Z) <= G = C(K,a) - C(K,a+1)     (first alternative), or
//   d_a(Z) + d_{a+1}(Z) >= M1 - G                     (second alternative),
// where d_s(Z) is the least moves from empty to Z in s slots and M1 = M(K, a, a-1, a-1).
// Prints the largest gaps (boards with and without the root) and whether each board passes.
// Build: g++ -O3 -march=native -o n2check n2check.cpp ; run: n2check K rho(K)+1, e.g. n2check 4 7, n2check 5 9
#include "../mid_core.h"
int get(std::vector<std::pair<Board,int>>&v,Board b){ auto it=std::lower_bound(v.begin(),v.end(),std::make_pair(b,-1)); return (it!=v.end()&&it->first==b)?it->second:-1; }
int main(int argc,char**argv){ int K=atoi(argv[1]), a=atoi(argv[2]); init(K);
  auto D0=bfs(a-1,0), A=bfs(a,0), B=bfs(a+1,0); int cg=get(A,1)-get(B,1);
  int M1=1<<30; for(auto&p:D0) if(p.first&1){ int x=get(A,p.first); if(x>=0) M1=std::min(M1,x+p.second);} 
  int wr=-1,wn=-1; Board br=0,bn=0; long cnt=0, second=0, bad=0;
  for(auto&p:B){ int pc=popcount(p.first); if(pc<1||pc>2) continue; cnt++; int d=get(A,p.first);
    int g = d<0 ? (1<<29) : d-p.second;
    if(p.first&1){ if(g>wr){wr=g;br=p.first;} } else { if(g>wn){wn=g;bn=p.first;} }
    if(g<=cg) continue;
    if(d>=0 && d+p.second>=M1-cg){ second++; printf("  second alternative used: %s (gap %d, d_a+d_a+1 = %d >= %d)\n",name(p.first).c_str(),g,d+p.second,M1-cg); continue; }
    bad++; printf("  FAILS at %s\n",name(p.first).c_str()); }
  printf("K=%d a=%d: G = %d-%d = %d, M1 = %d; %ld boards; largest gap with root %d (%s), without root %d (%s); second alternative needed %ld times -> %s\n",
    K,a,get(A,1),get(B,1),cg,M1,cnt,wr,name(br).c_str(),wn,name(bn).c_str(),second,bad?"N2 FAILS":"N2 holds");
  return bad?1:0;
}
