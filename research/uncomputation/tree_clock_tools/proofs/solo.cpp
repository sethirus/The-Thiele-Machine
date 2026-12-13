// SOLO at height h, room s: is the board holding only one child of the root (the other subtree untouched)
// on a least clean play?  Also the largest gap d_s(Z)-d_{s+1}(Z) over boards (Z, empty) on least plays (prefix),
// and d_{s-1}(Z)-d_s(Z) over boards root+(Z, empty) (suffix), against Delta(h-1,s) and Delta(h-1,s-1).
// usage: solo h s   (h <= 5)
#include "../mid_core.h"
typedef long long ll;
static int get(std::vector<std::pair<Board,int>>&v,Board b){ auto it=std::lower_bound(v.begin(),v.end(),std::make_pair(b,-1)); return (it!=v.end()&&it->first==b)?it->second:-1; }
int main(int argc,char**argv){ int h=atoi(argv[1]), s=atoi(argv[2]);
  init(h-1); auto Am=bfs(s-1,0), A0=bfs(s,0), A1=bfs(s+1,0);
  int Cs=get(A0,1), Cs1=get(A1,1), Csm=get(Am,1);
  init(h); auto F=bfs(s,0); auto Bk=bfs(s,1); int C=get(F,1);
  int w=(1<<h)-1; Board mask=(Board(1)<<w)-1;
  ll bestpre=-1, bestsuf=-1; bool solo=false, solosuf=false; Board zpre=0,zsuf=0;
  for(auto&p:F){ Board b=p.first; int g=get(Bk,b); if(g<0||p.second+g!=C) continue;
    Board L=(b>>1)&mask, R=(b>>(w+1))&mask; if(L!=0) continue; Board Z=R; if(!Z) continue;
    if(!(b&1)){ int x=get(A0,Z), y=get(A1,Z); ll gp=x-y; if(gp>bestpre){bestpre=gp;zpre=Z;} if(Z==1) solo=true; }
    else { int x=get(Am,Z), y=get(A0,Z); if(x<0) continue; ll gp=x-y; if(gp>bestsuf){bestsuf=gp;zsuf=Z;} if(Z==1) solosuf=true; } }
  printf("h=%d s=%d C=%d  Delta(h-1,s)=%d Delta(h-1,s-1)=%s | SOLO prefix %s, max prefix gap %lld ; SOLO suffix %s, max suffix gap %lld\n",
    h,s,C,Cs-Cs1,Csm<0?"inf":std::to_string(Csm-Cs).c_str(),solo?"yes":"NO",bestpre,solosuf?"yes":"NO",bestsuf);
}
