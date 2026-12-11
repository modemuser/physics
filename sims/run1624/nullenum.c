#include <stdio.h>
#include <stdlib.h>
static long gcd(long a,long b){a=labs(a);b=labs(b);while(b){long t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){
  long T=atol(argv[1]);
  FILE*f=fopen(argv[2],"w");
  long lo=-(T/2)-1;
  for(long a1=lo;a1<=T;a1++)
   for(long a2=a1;a2<=T;a2++)
    for(long a3=a2;a3<=T;a3++){
      long s=a1+a2+a3; long num=-(a1*a2+a1*a3+a2*a3);
      if(s==0){ continue; } /* s=0 forces e2=0 => a=(..) handled: need num==0 too */
      if(num % s) continue;
      long a4=num/s; if(a4<a3) continue;
      long t=s+a4; if(t<=0||t>T) continue;
      if(gcd(gcd(a1,a2),gcd(a3,a4))!=1) continue;
      fprintf(f,"%ld %ld %ld %ld\n",a1,a2,a3,a4);
    }
  fclose(f); return 0;}
