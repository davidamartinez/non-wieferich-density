#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
int ri[4096],x[4096],y[4096],c[4096],A[2048][2048];
int main(){
 int p,q;
 while(scanf("%d %d",&p,&q)==2){
 int n=p/2;
 for(int i=1;i<=n;i++) assert(scanf("%d %d %d",c+i,x+i,y+i)==3);
 for(int i=1;i<p;i++)for(int j=1;j<=p;j++)if(i*j%p==1){ri[i]=j;break;}
 for(int i=1;i<=n;i++) for(int j=1;j<=n;j++){
     int den=(j*j-i*i)%p; if(den<0)den+=p;
     long long num=2LL*i*(x[i]*c[j]-x[j]*c[i]);
     A[i][j]=(i==j)?y[i]:(num*ri[den]%p+p)%p;
 }
 int r=0;
 for(int j=1;j<=n;j++){
   int u=r+1;
   while(u<=n&&!A[u][j])u++;
   if(u>n) continue;
   r++;
   for(int k=j;k<=n;k++){int t=A[u][k]; A[u][k]=A[r][k]; A[r][k]=t;}
   for(int i=r+1;i<=n;i++)if(A[i][j]){
     int factor=p-A[i][j]*ri[A[r][j]]%p;
     for (int k=j;k<=n;k++) A[i][k]=(A[i][k]+factor*A[r][k])%p;
   }
 }
 int predicted=p/4-p/6+(q?2*(p/6):0);
 printf("%d %d %d %d %d\n",p,q,n,r,predicted);
 assert(r==predicted);
 }
}
