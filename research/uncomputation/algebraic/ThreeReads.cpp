// Four read-three variables on eight register states. See three_reads.md.
// A permutation stores the images of 0..7 in successive bytes, low first.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
#ifdef __SSSE3__
#include <tmmintrin.h>
#endif
using namespace std;

using P = uint64_t;
using Triple = array<P, 3>;
constexpr P one = 0x0706050403020100ULL;

unsigned image(P p, unsigned i) { return (p >> (8*i)) & 255; }

P scalar(P p, P q) {
    P r = 0;
    for (unsigned i = 0; i < 8; ++i)
        r |= P(image(q, image(p, i))) << (8*i);
    return r;
}

inline P then_do(P p, P q) {
#ifdef __SSSE3__
    return _mm_cvtsi128_si64(_mm_shuffle_epi8(_mm_cvtsi64_si128(q), _mm_cvtsi64_si128(p)));
#else
    return scalar(p, q);
#endif
}

P inverse(P p) {
    P r = 0;
    for (unsigned i = 0; i < 8; ++i)
        r |= P(i) << (8*image(p, i));
    return r;
}

struct Catalog {
    vector<Triple> choices, representatives;
    Catalog() {
        array<unsigned, 8> a{0,1,2,3,4,5,6,7};
        vector<P> group, flips;
        do {
            P p = 0;
            for (unsigned i = 0; i < 8; ++i) p |= P(a[i]) << (8*i);
            group.push_back(p);
            if (p != one && scalar(p, p) == one) flips.push_back(p);
        } while (next_permutation(a.begin(), a.end()));
        set<Triple> seen;
        for (P p : flips) for (P q : flips) {
            P r = scalar(p, q);
            if (r != then_do(p, q)) throw logic_error("wrong composition order");
            if (r == one || scalar(r, r) != one) continue;
            Triple t{p, q, r};
            choices.push_back(t);
            if (seen.count(t)) continue;
            representatives.push_back(t);
            for (P u : group) {
                Triple v = t;
                for (P& x : v) x = scalar(scalar(u, x), inverse(u));
                seen.insert(v);
            }
        }
        if (seen != set<Triple>(choices.begin(), choices.end()))
            throw logic_error("incomplete conjugation orbits");
        cout << group.size() << " permutations, " << flips.size() << " nonidentity involutions, "
             << choices.size() << " triples, " << representatives.size() << " orbits" << endl;
    }
};

// Compile each subword with the absent variables stripped. Bind in order
// 0,3,1,2 to test the cheaper constraints before entering the inner loop.
template<uint64_t W, int mask, int counts = 0>
inline P run(const Triple& a, const Triple& b, const Triple& c, const Triple& d) {
    if constexpr (!W) return one;
    else {
        constexpr int x = int(W >> 44) - 1;
        static_assert(0 <= x && x < 4);
        constexpr auto rest = (W << 4) & 0xffffffffffffULL;
        if constexpr (!(mask & (1 << x))) return run<rest, mask, counts>(a,b,c,d);
        else {
            constexpr int at = (counts >> (2*x)) & 3;
            static_assert(at < 3);
            auto& t = x == 0 ? a : x == 1 ? c : x == 2 ? d : b;
            return then_do(t[at], run<rest, mask, counts+(1<<(2*x))>(a,b,c,d));
        }
    }
}

template<uint64_t W>
void check(const Catalog& cat) {
    uint64_t triples = 0, fours = 0;
    for (const Triple& a : cat.representatives) {
        vector<Triple> bs, cs, ds;
        for (auto& x : cat.choices) {
            if (run<W,9>(a,x,x,x) == one) bs.push_back(x);
            if (run<W,3>(a,x,x,x) == one) cs.push_back(x);
            if (run<W,5>(a,x,x,x) == one) ds.push_back(x);
        }
        for (auto& b : bs) {
            vector<Triple> good;
            for (auto& d : ds)
                if (run<W,12>(a,b,d,d) == one && run<W,13>(a,b,d,d) == one)
                    good.push_back(d);
            for (auto& c : cs) {
                if (run<W,10>(a,b,c,c) != one || run<W,11>(a,b,c,c) != one) continue;
                ++triples;
                for (auto& d : good) {
                    if (run<W,6>(a,b,c,d) != one || run<W,7>(a,b,c,d) != one ||
                        run<W,14>(a,b,c,d) != one) continue;
                    ++fours;
                    if (run<W,15>(a,b,c,d) != one)
                        throw logic_error("nonidentity on all four inputs");
                }
            }
        }
    }
    cout << "0" << hex << W - 0x111111111111ULL << dec << " " << triples << " " << fours << endl;
}

int main() {
    Catalog cat;
    check<0x123142314234ULL>(cat);
    check<0x123142314324ULL>(cat);
    check<0x123412341234ULL>(cat);
}
