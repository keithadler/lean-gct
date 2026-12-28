// Estimate 8 H_t - 1. One word evolves 64 independent left sides at once.
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <random>
using W = std::uint64_t;
constexpr int last = 42;
static W output(const W *base, int t, W x, W y) {
    W a[2*last+1];
    for (int i=0; i<=2*t; ++i) a[i]=base[i];
    a[t]=x;
    a[t+1]=y;
    for (int n=2*t-1; n>0; n-=2)
        for (int i=0; i<n; ++i) a[i]^=a[i+1]|a[i+2];
    return a[0];
}

int main() {
    std::cout << "t,energy,standard_error" << std::endl;
    for (int t=16; t<=last; ++t) {
        std::mt19937_64 g(20001331+t);
        W base[2*last+1];
        const int B=8, N=B*64, R=50000;
        double s=0, q=0;
        for (int r=0; r<R; ++r) {
            for (int i=t+2; i<=2*t; ++i) base[i]=-(g()&1);
            int counts[8]={};
            for (int batch=0; batch<B; ++batch) {
                for (int i=0; i<=t+1; ++i) base[i]=g();
                W a=output(base,t,0,0), x=output(base,t,~W(0),0)^a;
                W y=output(base,t,0,~W(0))^a, z=output(base,t,~W(0),~W(0))^a;
                for (int k=0; k<8; ++k)
                    counts[k]+=__builtin_popcountll((k&1?x:~x)&(k&2?y:~y)&(k&4?z:~z));
            }
            // Distinct sample indices, allowing equal sampled bit strings.
            int hits=0;
            for (int n:counts) hits+=n*(n-1);
            double e=8.*hits/(N*(N-1))-1;
            s+=e;
            q+=e*e;
        }
        // The independent units for uncertainty are the R right-side draws.
        std::cout << std::setprecision(12) << t << ',' << s/R << ','
                  << std::sqrt((q-s*s/R)/(double(R)*(R-1))) << std::endl;
    }
}
