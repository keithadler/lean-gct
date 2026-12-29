// Every elementary rule on every ring width up to MAXN, from every starting row.
// Prints rule,width,longest loop,longest loop up to rotation,longest childhood,share of rows on loops,share with no parent,graph hash,graph hash up to rotation
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64; typedef uint32_t u32;
static u64 mix(u64 x){x+=0x9e3779b97f4a7c15ull;x=(x^x>>30)*0xbf58476d1ce4e5b9ull;x=(x^x>>27)*0x94d049bb133111ebull;return x^x>>31;}
static int S;static u32*f,*deg,*q,*dep;static u64*h,*buf;static char*on;
static u64 leastRotation(u64*s,int n){int i=0,j=1,k=0;while(i<n&&j<n&&k<n){u64 a=s[(i+k)%n],b=s[(j+k)%n];if(a==b){k++;continue;}if(a>b)i+=k+1;else j+=k+1;if(i==j)j++;k=0;}
 int m=i<j?i:j;u64 r=mix(n);for(int t=0;t<n;t++)r=mix(r^s[(m+t)%n])+t;return r;}
// Shape of a map: trees hashed as multisets, loops as cyclic words of trees.
static u64 shape(int n,int*L,int*T,double*C,double*G){
 memset(deg,0,n*4);for(int i=0;i<n;i++)deg[f[i]]++;
 int qt=0,g=0;for(int i=0;i<n;i++){h[i]=0;dep[i]=0;on[i]=1;if(!deg[i]){q[qt++]=i;g++;}}
 *T=0;for(int k=0;k<qt;k++){u32 x=q[k],y=f[x];on[x]=0;h[y]+=mix(h[x]^0xabcdef);if(dep[x]+1>dep[y])dep[y]=dep[x]+1;if(!--deg[y])q[qt++]=y;}
 for(int i=0;i<n;i++)if(on[i]&&(int)dep[i]>*T)*T=dep[i];
 *L=0;u64 r=0;for(int i=0;i<n;i++)if(on[i]==1){int m=0;u32 x=i;while(on[x]==1){on[x]=2;buf[m++]=mix(h[x]+7);x=f[x];}if(m>*L)*L=m;r+=mix(leastRotation(buf,m));}
 *C=(double)(n-qt)/n;*G=(double)g/n;return r;}
int main(int c,char**v){int lo=atoi(v[1]),hi=atoi(v[2]);S=1<<hi;f=malloc(S*4);deg=malloc(S*4);q=malloc(S*4);dep=malloc(S*4);h=malloc(S*8);buf=malloc(S*8);on=malloc(S);u32*F=malloc(S*4),*id=malloc(S*4);
 for(int N=lo;N<=hi;N++){int n=1<<N,M=n-1,k=0;u32*rep=malloc(n*4);
  for(int x=0;x<n;x++){u32 b=x,y=x;for(int i=1;i<N;i++){y=((y<<1)|(y>>(N-1)))&M;if(y<b)b=y;}if(b==(u32)x){id[x]=k;rep[k++]=x;}else id[x]=id[b];}
  for(int R=0;R<256;R++){
   for(int x=0;x<n;x++){u32 l=((x<<1)|(x>>(N-1)))&M,r=((x>>1)|(x<<(N-1)))&M,o=0;for(int p=0;p<8;p++)if(R>>p&1)o|=(p&4?l:~l)&(p&2?x:~x)&(p&1?r:~r);F[x]=o&M;}
   int L,T,L2,T2;double C,G,C2,G2;memcpy(f,F,n*4);u64 a=shape(n,&L,&T,&C,&G);
   for(int i=0;i<k;i++)f[i]=id[F[rep[i]]];u64 b=shape(k,&L2,&T2,&C2,&G2);
   printf("%d,%d,%d,%d,%d,%.6f,%.6f,%016llx,%016llx\n",R,N,L,L2,T,C,G,(unsigned long long)a,(unsigned long long)b);}
  free(rep);}
}
