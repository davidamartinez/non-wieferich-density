// Independent modular check. Build p-scaled rational entries directly from endpoint sums.
// A[C,C] is a diagonal rescaling of this matrix, so this tests the stronger identity.
#include <vector>
#include <cassert>
#include <iostream>
#include <cstdlib>
using namespace std;
void test(int p){
 const int n=p/2;
 auto mod=[p](long long x){return int((x%p+p)%p);};
 vector<int> inv(p),S,s(n+1),d(n+1),e(n+1);
 for(int i=1;i<p;i++){int j=1;while(mod(i*j)!=1)j++;inv[i]=j;}
 for(int t=2;t<=n;t+=2)if(3*t>p){S.push_back(t);s[t]=1;}
 int r=S.size();
 vector<int> X((n+1)*r),Y((n+1)*r);
 for(int a=1;a<=n;a++){
   int poles=0;
   for(int h:{2,3})for(int i=-a;i<=a;i++){
     int den=abs(h*i-1);
     if((a-i)%2||den>=h*a)continue;
     int z=0;
     if(den%p==0){++poles;assert(s[a]&&h==3&&den==p);z=h;}
     else if(!s[a])z=mod(h*inv[den%p]);
     d[a]=mod(d[a]+(h==2?1:-1)*z);
     e[a]=mod(e[a]+(h==2?1:-1)*z*z);
   }
   assert(poles==s[a]);
   for(int j=0;j<r;j++){
     int t=S[j];
     if(s[a]){X[a*r+j]=t==a?3:0;Y[a*r+j]=t==a?-3:0;}
     else{X[a*r+j]=mod(inv[t+a]-inv[mod(t-a)]);Y[a*r+j]=mod(inv[t+a]+inv[mod(t-a)]);}
   }
 }
 int bad=0;
 for(int a=1;a<=n;a++)for(int b=1;b<=n;b++){
   int lhs=a==b?e[a]:mod(2LL*a*inv[mod(b*b-a*a)]*(d[a]*(1-s[b])-d[b]*(1-s[a])));
   long long rhs=0;
   for(int j=0;j<r;j++)rhs+=X[a*r+j]*Y[b*r+j];
   if(lhs!=mod(rhs))bad++;
 }
 cout<<p<<" | size "<<n<<" | points "<<r<<" | entries "<<n*n<<" | mismatches "<<bad<<endl;
 if(p==1093||p==3511)assert(!bad);else assert(bad);
}
int main(){for(int p:{1091,1093,3511,3517})test(p);}
