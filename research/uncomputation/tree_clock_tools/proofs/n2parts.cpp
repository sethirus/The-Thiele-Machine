// (N2) of tree-clock.md at height K, a = rho(K)+1, board by board, against the proved bounds:
//   one penny of height i:               gap = Delta(i,a)
//   separate pennies of heights i, i':    gap <= max(Delta(i,a),Delta(i',a)) + min(Delta(i,a-1),Delta(i',a-1))
//   nested pennies, upper of height i, lower of height i':
//        gap <= Delta(i,a) - Delta(i',a-1) + D(i,a) + sum_{i'<h<i} D(h,a-1)
//        and gap = Delta(i,a) exactly when the lower penny is a leaf (d_S = C(i,S) - 1)
// where Delta(h,S) = C(h,S)-C(h,S+1), D(h,s) = U(h,s)-C(h,s) is the excess of the two-switch construction
// U(h,s) = C(h-1,s)+C(h-1,s-1)+1+M(h-1,s-1,s-2,s-2), and gap = d_a(Z)-d_{a+1}(Z).
// Checks every bound against the searched gap and prints which bounds are at most G = C(K,a)-C(K,a+1).
// usage: n2parts K a      e.g. n2parts 4 7, n2parts 5 9 (about a minute)
#include "../mid_core.h"
typedef long long ll; const ll INF=1LL<<40;
static int get(std::vector<std::pair<Board,int>>&v,Board b){ auto it=std::lower_bound(v.begin(),v.end(),std::make_pair(b,-1)); return (it!=v.end()&&it->first==b)?it->second:-1; }
static ll cleanC(int h,int S){ if(S<1) return INF; init(h); auto v=bfs(S,0); int c=get(v,1); return c<0?INF:c; }
static ll M(int h,int A,int B,int cap){ if(A<1||B<1||cap<1) return INF; init(h); auto x=bfs(A,0), y=bfs(B,0); ll best=INF;
  for(auto&p:x) if((p.first&1)&&popcount(p.first)<=cap){ int q=get(y,p.first); if(q>=0) best=std::min(best,(ll)p.second+q);} return best; }
int main(int argc,char**argv){ int K=atoi(argv[1]), a=atoi(argv[2]);
  std::map<std::pair<int,int>,ll> Cm; auto C=[&](int h,int S)->ll{ auto k=std::make_pair(h,S); if(!Cm.count(k)) Cm[k]=cleanC(h,S); return Cm[k]; };
  auto Dl=[&](int h,int S)->ll{ ll x=C(h,S), y=C(h,S+1); return (x>=INF||y>=INF)?INF:x-y; };
  auto Dx=[&](int h,int s)->ll{ if(h==0) return 0; ll u=C(h-1,s)+C(h-1,s-1)+1+M(h-1,s-1,s-2,s-2); ll c=C(h,s); return (u>=INF||c>=INF)?INF:u-c; };
  std::map<std::pair<int,int>,ll> Dm; auto D=[&](int h,int s)->ll{ auto k=std::make_pair(h,s); if(!Dm.count(k)) Dm[k]=Dx(h,s); return Dm[k]; };
  for(int h=0;h<=K;h++){ C(h,a-1); C(h,a); C(h,a+1); D(h,a); D(h,a-1); }
  ll G=Dl(K,a); printf("K=%d a=%d: G = C(K,a)-C(K,a+1) = %lld\n",K,a,G);
  printf("  defects D(h,a-1), D(h,a) for h=0..%d:",K); for(int h=0;h<=K;h++){ ll x=D(h,a-1), y=D(h,a); printf(" (%s,%s)", x>=INF?"-":std::to_string(x).c_str(), y>=INF?"-":std::to_string(y).c_str()); } printf("\n");
  init(K); std::vector<int> ht(NODES); std::function<void(int,int)> mk=[&](int h,int r){ ht[r]=h; if(!h) return; mk(h-1,r+1); mk(h-1,r+(1<<h)); }; mk(K,0);
  auto A=bfs(a,0), B=bfs(a+1,0); long bad=0, over=0, n=0;
  for(auto&p:B){ Board b=p.first; int pc=popcount(b); if(pc<1||pc>2) continue; int da=get(A,b); if(da<0) continue; n++; ll gap=da-p.second;
    std::vector<int> nd; for(int x=0;x<NODES;x++) if(b&bit(x)) nd.push_back(x); ll bound; const char* kind;
    if(pc==1){ bound=Dl(ht[nd[0]],a); kind="one"; }
    else { int x=nd[0], y=nd[1]; int i=ht[x], j=ht[y]; bool nested = y>x && y < x+(1<<(i+1))-1;
      if(!nested){ bound=std::max(Dl(i,a),Dl(j,a))+std::min(Dl(i,a-1),Dl(j,a-1)); kind="separate"; }
      else if(j==0){ bound=Dl(i,a); kind=(x==0)?"root+leaf":"nest+leaf"; if(gap!=bound){ bad++; printf("  LEAF RULE FAILS %s\n",name(b).c_str()); } }
      else { bound=Dl(i,a)-Dl(j,a-1)+D(i,a); for(int h=j+1;h<i;h++) bound+=D(h,a-1); kind=(x==0)?"root+":"nested"; } }
    if(gap>bound){ bad++; printf("  BOUND FAILS %s %s: gap %lld > %lld\n",kind,name(b).c_str(),gap,bound); }
    if(bound>G){ over++; printf("  bound above G: %-8s %-22s gap %4lld  bound %4lld\n",kind,name(b).c_str(),gap,bound); } }
  printf("K=%d: %ld boards; every bound holds: %s; bounds above G: %ld\n",K,n,bad?"NO":"yes",over); return bad?1:0; }
