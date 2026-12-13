// Boards of one or two pennies: checks the exact forms of tree-clock.md.
//   one penny x of height i:            d_S({x}) = C(i,S)
//   two separate pennies, heights i,i':  d_S = min(C(i,S)+C(i',S-1), C(i',S)+C(i,S-1))
//   two nested pennies x above y:        d_S >= C(i,S) - C(i',S-1)   (reports how often it is exact)
// C(i,S) is computed by a separate search on the height-i tree.
// usage: pairs K S0 S1   (rooms S0..S1 on the height-K tree)
#include "../mid_core.h"
int get(std::vector<std::pair<Board,int>>&v,Board b){ auto it=std::lower_bound(v.begin(),v.end(),std::make_pair(b,-1)); return (it!=v.end()&&it->first==b)?it->second:-1; }
const int INF=1<<29;
int main(int argc,char**argv){ int K=atoi(argv[1]), S0=atoi(argv[2]), S1=atoi(argv[3]);
  // clean clocks C[i][S] for i<=K, S0-1<=S<=S1
  std::vector<std::vector<int>> C(K+1,std::vector<int>(S1+2,INF));
  for(int i=0;i<=K;i++){ init(i); for(int S=std::max(1,S0-1);S<=S1;S++){ auto v=bfs(S,0); int c=get(v,1); C[i][S]=c<0?INF:c; } }
  init(K); std::vector<int> ht(NODES); std::function<void(int,int)> mk=[&](int h,int r){ ht[r]=h; if(!h) return; mk(h-1,r+1); mk(h-1,r+(1<<h)); }; mk(K,0);
  auto inside=[&](int x,int y){ return y>=x && y < x+(1<<(ht[x]+1))-1; };
  auto c=[&](int i,int S){ return (S<1)?INF:C[i][S]; };
  long bad=0;
  for(int S=S0;S<=S1;S++){ auto D=bfs(S,0); long n1=0,n2=0,n3=0,ex3=0;
    for(auto&p:D){ Board b=p.first; int pc=popcount(b); if(pc<1||pc>2) continue; int d=p.second; std::vector<int> nd; for(int n=0;n<NODES;n++) if(b&bit(n)) nd.push_back(n);
      if(pc==1){ n1++; if(d!=c(ht[nd[0]],S)){ bad++; printf("  one penny %s: %d vs C=%d\n",name(b).c_str(),d,c(ht[nd[0]],S)); } continue; }
      int x=nd[0], y=nd[1];
      if(!inside(x,y)){ n2++; int i=ht[x], j=ht[y]; long f=std::min((long)c(i,S)+c(j,S-1),(long)c(j,S)+c(i,S-1)); if(f>=INF) f=-1;
        if(d!=f){ bad++; printf("  separate %s: %d vs %ld\n",name(b).c_str(),d,f);} }
      else { n3++; int i=ht[x], j=ht[y]; long lb=(long)c(i,S)-c(j,S-1); if(c(j,S-1)>=INF||c(i,S)>=INF) lb=-INF;
        if(d<lb){ bad++; printf("  nested %s: %d below %ld\n",name(b).c_str(),d,lb);} if(d==lb) ex3++; } }
    printf("K=%d S=%d: %ld one-penny, %ld separate pairs, %ld nested pairs (lower bound exact for %ld)\n",K,S,n1,n2,n3,ex3); fflush(stdout); }
  printf("%s\n",bad?"MISMATCH":"all exact forms hold"); return bad?1:0; }
