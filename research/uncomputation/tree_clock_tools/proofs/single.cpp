// least room to reach the root of height k from board {a}, for each a
#include <bits/stdc++.h>
using namespace std; typedef uint64_t B; int H,N; vector<B> needs;
void br(int h,int r){ if(!h) return; int l=r+1,rr=r+(1<<h); needs[r]=(1ULL<<l)|(1ULL<<rr); br(h-1,l); br(h-1,rr);}
string lab(int h,int r,int n){ if(n==r) return "*"; int rt=r+(1<<h); if(n<rt) return "L"+(n==r+1?string():lab(h-1,r+1,n)); return "R"+(n==rt?string():lab(h-1,rt,n)); }
bool reach(B start,int S){ unordered_set<B> seen{start}; vector<B> st{start}; while(!st.empty()){B b=st.back();st.pop_back(); if(b&1) return true; bool full=__builtin_popcountll(b)>=S; for(int n=0;n<N;n++){ if((b&needs[n])!=needs[n]||(full&&!(b>>n&1))) continue; B c=b^(1ULL<<n); if(seen.insert(c).second) st.push_back(c);} } return false; }
int main(int argc,char**argv){ H=atoi(argv[1]); N=(1<<(H+1))-1; needs.assign(N,0); br(H,0);
 int r0=1; while(!reach(0,r0)) r0++; printf("height %d rho %d\n",H,r0);
 for(int a=1;a<N;a++){ int r=1; while(!reach(1ULL<<a,r)) r++; if(r!=r0) printf("  from %s: %d\n",lab(H,0,a).c_str(),r);} }
