// Independent floating-point run of the box argument of Section 7 for orders 3, 4, 5.
// It shares no code with the exact programs and chooses its own subdivision.
// Double precision with relative margin 1e-9: a test, not part of the proof.
#include <cstdio>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std;
typedef vector<double> V;
const double p=19/16.,Q=19/8.,R=19/13.,s=19/24.,pd=19/3.;
int n; long nodes,boxes,sym,sub,uni,maxdepth; double worst;
int coset(int d){return n%2?0:d%2;}
bool corner_test(const V&l,const V&u){
  int m=n-1; V f(n,1.),g(n,1.);
  for(int i=0;i<m;i++){double a=(l[i]+u[i])/2,b=(l[m+i]+u[m+i])/2;f[i+1]=a*a;g[i+1]=b*b;}
  // m_d = sum_z A[d][z] h_z ; alternate h ~ (A^T k)^(Q-1), pi ~ m^s
  vector<V> A(n,V(n,0.));
  for(int x=0;x<n;x++)for(int y=0;y<n;y++)A[((x-y)%n+n)%n][(x+y)%n]+=f[x]*g[y];
  V k(n,1.);
  for(int it=0;it<40;it++){
    V h(n),mm(n,0.); double tot[2]={0,0};
    for(int z=0;z<n;z++){double c=0;for(int d=0;d<n;d++)c+=A[d][z]*k[d];h[z]=pow(c,Q-1);}
    for(int d=0;d<n;d++){for(int z=0;z<n;z++)mm[d]+=A[d][z]*h[z];mm[d]=pow(mm[d],s)+1e-12;tot[coset(d)]+=mm[d];}
    for(int d=0;d<n;d++)k[d]=pow(mm[d]/tot[coset(d)],-5/19.);
  }
  V vf(n,1.),vg(n,1.);
  for(int i=0;i<m;i++){
    double a=l[i]*l[i],b=u[i]*u[i];vf[i+1]=(pow(b,p)-pow(a,p))/(b-a)/p;
    a=l[m+i]*l[m+i];b=u[m+i]*u[m+i];vg[i+1]=(pow(b,p)-pow(a,p))/(b-a)/p;}
  double nf=0,ng=0;for(int i=0;i<n;i++){nf+=pow(vf[i],pd);ng+=pow(vg[i],pd);}
  nf=pow(nf,1/pd);ng=pow(ng,1/pd);
  for(int a=0;a<1<<m;a++){
    double bf=0;for(int i=0;i<n;i++){if(i){double t=(a>>(i-1)&1)?u[i-1]:l[i-1];f[i]=t*t;}bf+=f[i]*vf[i];}
    for(int b=0;b<1<<m;b++){
      double bg=0;for(int i=0;i<n;i++){if(i){double t=(b>>(i-1)&1)?u[m+i-1]:l[m+i-1];g[i]=t*t;}bg+=g[i]*vg[i];}
      double col[5]={0,0,0,0,0};
      for(int x=0;x<n;x++)for(int y=0;y<n;y++)col[(x+y)%n]+=f[x]*g[y]*k[((x-y)%n+n)%n];
      double c[2]={0,0};for(int z=0;z<n;z++)c[coset(z)]+=pow(col[z],Q);
      double L=pow(pow(c[0],R/Q)+pow(c[1],R/Q),1/R),rhs=(bf/nf)*(bg/ng);
      if(L>rhs*(1-1e-9))return false;
    }}
  return true;}
void visit(V l,V u,int depth){
  nodes++;maxdepth=max(maxdepth,(long)depth);int m=n-1;
  double big=0,small=1;for(int i=0;i<2*m;i++)small=min(small,l[i]);
  for(int i=0;i<2*m;i++){int x=i%m+1;if((n%2||x%2)&&i)big=max(big,l[i]);}
  if(big>u[0]){sym++;return;}
  if(small*small>=.5){uni++;return;}
  double off=0;for(int i=0;i<2*m;i++){int x=i%m+1;if(n%2||x%2)off=max(off,u[i]);}
  if(off*off<=1/256.){sub++;return;}
  if(corner_test(l,u)){boxes++;return;}
  if(depth>60){printf("inconclusive\n");exit(1);}
  int j=0;for(int i=0;i<2*m;i++)if(u[i]-l[i]>u[j]-l[j]+1e-15)j=i;
  double c=(l[j]+u[j])/2;V a=l,b=u;a[j]=c;b[j]=c;visit(l,b,depth+1);visit(a,u,depth+1);}
int main(){for(n=3;n<=5;n++){nodes=boxes=sym=sub=uni=maxdepth=0;
  visit(V(2*n-2,0.),V(2*n-2,1.),0);
  printf("order %d: %ld nodes, %ld boxes by corners, symmetry %ld, subgroup %ld, uniform %ld, depth %ld\n",n,nodes,boxes,sym,sub,uni,maxdepth);}}
