#include <bits/stdc++.h>

#pragma GCC optimize("O3")
#pragma GCC optimize("unroll-loops")

using namespace std;

const int seed = 523;
const float time_lim = 1;
const int m_iter = 25000;
const int early = 100;
const int hard_base = 900;

int N, S, L, M, K, P;
int sp, mp, R;
int mx1, mx2;
mt19937 rng(seed);

struct F {
    int id, ga, la, gb, lb;
};

struct Rt {
    int sa, ka, m, sb, kb;
};

struct Cand {
    int m, sa, ka, sb, kb;
};

int gp(int g, int s, int k) { return g * sp * K + (s % sp) * K + k; }
int il(int g, int l, int s) { return g * L * S + l * S + s; }
int is(int g, int s, int m, int k) {
    return g * S * M * K + s * M * K + m * K + k;
}

static inline void dec_port(int port, int &g, int &s_local, int &k) {
    g = port / (sp * K);
    int rem = port % (sp * K);
    s_local = rem / K;
    k = rem % K;
}

static inline int leafId(int g, int l) { return g * L + l; }

static inline uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ull;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ull;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebull;
    return x ^ (x >> 31);
}

static inline void hash_combine_u64(uint64_t &h, uint64_t v) {
    h = splitmix64(h ^ (v + 0x9e3779b97f4a7c15ull + (h << 6) + (h >> 2)));
}

static inline int ceil_div(int a, int b) {
    return (a + b - 1) / b;
}

static int compute_lower_bound(const vector<F> &fs) {
    const int Q = (int)fs.size();
    if (Q == 0) return 0;
    
    const int leafN = N * L;
    
    vector<int> leafOcc(leafN, 0);
    for (auto &f : fs) {
        leafOcc[leafId(f.ga, f.la)]++;
        leafOcc[leafId(f.gb, f.lb)]++;
    }
    int lb1 = 1;
    for (int x : leafOcc)
        lb1 = max(lb1, ceil_div(x, S));
    
    vector<int> gpDemand(N * N, 0);
    for (auto &f : fs) {
        gpDemand[f.ga * N + f.gb]++;
    }
    int gpCap = mp * sp * K;
    int lb2 = 1;
    for (int i = 0; i < N * N; ++i) {
        if (gpDemand[i] > 0) {
            int perPlane = ceil_div(gpDemand[i], P);
            lb2 = max(lb2, ceil_div(perPlane, gpCap));
        }
    }
    
    int totalCap = M * (R / 2);
    int lb3 = ceil_div(Q, totalCap);
    if (lb3 < 1) lb3 = 1;
    
    return max({lb1, lb2, lb3});
}

static inline int score_dc_delta(const vector<vector<int>> &prv,
        const vector<vector<int>> &cur,
        int m, int u, int v) {
    if (cur[m][u] == v)
        return 0;
    if (cur[m][u] != -1 || cur[m][v] != -1)
        return INT_MAX / 4;
    int dc = 0;
    if (prv[m][u] != v)
        dc++;
    if (prv[m][u] != -1 && prv[m][u] != v)
        dc++;
    if (prv[m][v] != -1 && prv[m][v] != u)
        dc++;
    return dc;
}

static bool try_construct_cap(const vector<F> &fs,
        const vector<vector<int>> &prv,
        vector<vector<int>> &cur, vector<Rt> &crt,
        int cap, double timeBudget,
        int &outMx) {
    const int Q = (int)fs.size();
    if (Q == 0) {
        outMx = 0;
        cur = prv;
        crt.clear();
        return true;
    }

    const clock_t t0 = clock();
    const int leafN = N * L;

    vector<int> leafOcc(leafN, 0);
    for (auto &f : fs) {
        leafOcc[leafId(f.ga, f.la)]++;
        leafOcc[leafId(f.gb, f.lb)]++;
    }

    vector<int> ord(Q);
    iota(ord.begin(), ord.end(), 0);
    sort(ord.begin(), ord.end(), [&](int a, int b) {
            const F &x = fs[a];
            const F &y = fs[b];
            int px = leafOcc[leafId(x.ga, x.la)] + leafOcc[leafId(x.gb, x.lb)];
            int py = leafOcc[leafId(y.ga, y.la)] + leafOcc[leafId(y.gb, y.lb)];
            if (px != py)
                return px > py;
            return x.id < y.id;
            });

    int maxAttempts = 10;
    if (cap <= 3)
        maxAttempts = 25;
    else if (cap <= 6)
        maxAttempts = 15;

    vector<int> c1(mx1), c2(mx2);
    vector<int> leafPlaneLoad(leafN * P);
    vector<int> leafPlaneMin(leafN * P);

    for (int attempt = 0; attempt < maxAttempts; ++attempt) {
        if ((double)(clock() - t0) / CLOCKS_PER_SEC > timeBudget)
            break;

                if (attempt) {
            for (int i = 0; i < Q;) {
                int j = i;
                const F &x = fs[ord[i]];
                int px = leafOcc[leafId(x.ga, x.la)] + leafOcc[leafId(x.gb, x.lb)];
                while (j < Q) {
                    const F &y = fs[ord[j]];
                    int py = leafOcc[leafId(y.ga, y.la)] + leafOcc[leafId(y.gb, y.lb)];
                    if (py != px)
                        break;
                    ++j;
        }
                shuffle(ord.begin() + i, ord.begin() + j, rng);
                i = j;
            }
        }

        cur.assign(M, vector<int>(R, -1));
        crt.assign(Q, Rt{-1, -1, -1, -1, -1});
        fill(c1.begin(), c1.end(), 0);
        fill(c2.begin(), c2.end(), 0);
        fill(leafPlaneLoad.begin(), leafPlaneLoad.end(), 0);
        fill(leafPlaneMin.begin(), leafPlaneMin.end(), 0);
        outMx = 0;

        vector<vector<int>> planeMOrd(P);
        for (int p = 0; p < P; ++p) {
            planeMOrd[p].resize(mp);
            iota(planeMOrd[p].begin(), planeMOrd[p].end(), 0);
            shuffle(planeMOrd[p].begin(), planeMOrd[p].end(), rng);
        }

        bool ok = true;
        int step = 0;
        for (int idx : ord) {
            if ((++step & 2047) == 0) {
                if ((double)(clock() - t0) / CLOCKS_PER_SEC > timeBudget) {
                    ok = false;
                    break;
                }
            }
            const F &f = fs[idx];
            const int laId = leafId(f.ga, f.la);
            const int lbId = leafId(f.gb, f.lb);

            vector<pair<int, int>> planeKeys;
            planeKeys.reserve(P);
            for (int p = 0; p < P; ++p) {
                int m1 = leafPlaneMin[laId * P + p];
                int m2 = leafPlaneMin[lbId * P + p];
                int key = max(m1, m2);
                key = (key << 16) + leafPlaneLoad[laId * P + p] + leafPlaneLoad[lbId * P + p];
                planeKeys.push_back({key, p});
            }
            sort(planeKeys.begin(), planeKeys.end());

            vector<int> candPlanes;
            int numCandPlanes = min(P, 4);
            for (int i = 0; i < numCandPlanes; ++i)
                candPlanes.push_back(planeKeys[i].second);

            int bm = -1, bsa = -1, bka = -1, bsb = -1, bkb = -1;
            int bu = -1, bv = -1;
            int bestNmx = INT_MAX;
            int bestDc = INT_MAX;
            int bestSum = INT_MAX;
            bool fnd = false;

            for (int p : candPlanes) {
                int ss = p * sp;
                int ms = p * mp;

                vector<pair<int, int>> aSpines, bSpines;
                aSpines.reserve(sp);
                bSpines.reserve(sp);

                for (int sl = 0; sl < sp; ++sl) {
                    int sa = ss + sl;
                    int va = c1[il(f.ga, f.la, sa)];
                    aSpines.push_back({va, sl});

                    int sb = ss + sl;
                    int vb = c1[il(f.gb, f.lb, sb)];
                    bSpines.push_back({vb, sl});
                }
                sort(aSpines.begin(), aSpines.end());
                sort(bSpines.begin(), bSpines.end());

                int saLim = min(sp, 8);
                int sbLim = min(sp, 8);
                
                int off = (int)(rng() % (unsigned)mp);
                const auto &mOrd = planeMOrd[p];

                for (int ia = 0; ia < saLim; ++ia) {
                    int sa_l = aSpines[ia].second;
                    int sa = ss + sa_l;
                    for (int ib = 0; ib < sbLim; ++ib) {
                        int sb_l = bSpines[ib].second;
                        int sb = ss + sb_l;

                        const int oxcTry = min(mp, 6);
                        for (int t = 0; t < oxcTry; ++t) {
                            int m = ms + mOrd[(off + t) % mp];
                            for (int ka = 0; ka < K; ++ka) {
                                int u = gp(f.ga, sa, ka);
                                for (int kb = 0; kb < K; ++kb) {
                                    int v = gp(f.gb, sb, kb);
                                    if (u == v) continue;
                                    if (cur[m][u] != -1 && cur[m][u] != v) continue;
                                    if (cur[m][v] != -1 && cur[m][v] != u) continue;

                                    int i1 = il(f.ga, f.la, sa);
                                    int i2 = il(f.gb, f.lb, sb);
                                    int i3 = is(f.ga, sa, m, ka);
                                    int i4 = is(f.gb, sb, m, kb);

                                    int v1 = c1[i1] + 1;
                                    int v2 = c1[i2] + 1;
                                    int v3 = c2[i3] + 1;
                                    int v4 = c2[i4] + 1;
                                    int fmx = max({v1, v2, v3, v4});
                                    if (fmx > cap) continue;
                                    int nmx = max(outMx, fmx);

                                    int dc = score_dc_delta(prv, cur, m, u, v);
                                    if (dc >= INT_MAX / 8) continue;

                                    int sumV = v1 + v2 + v3 + v4;

                                    if (!fnd ||
                                            nmx < bestNmx ||
                                            (nmx == bestNmx && dc < bestDc) ||
                                            (nmx == bestNmx && dc == bestDc && sumV < bestSum) ||
                                            (nmx == bestNmx && dc == bestDc && sumV == bestSum && (rng() & 1))) {
                                        fnd = true;
                                        bestNmx = nmx;
                                        bestDc = dc;
                                        bestSum = sumV;
                                        bm = m;
                                        bsa = sa;
                                        bka = ka;
                                        bsb = sb;
                                        bkb = kb;
                                        bu = u;
                                        bv = v;

                                        if (nmx == outMx && dc == 0)
                                            goto chosen;
                                    }
                                }
                            }
                        }
                    }
                }
            }
chosen:;

            if (!fnd) {
                ok = false;
                break;
            }

            cur[bm][bu] = bv;
            cur[bm][bv] = bu;
            crt[f.id] = {bsa, bka, bm, bsb, bkb};

            int i1 = il(f.ga, f.la, bsa);
            int i2 = il(f.gb, f.lb, bsb);
            int i3 = is(f.ga, bsa, bm, bka);
            int i4 = is(f.gb, bsb, bm, bkb);
            c1[i1]++;
            c1[i2]++;
            c2[i3]++;
            c2[i4]++;
            outMx = max({outMx, c1[i1], c1[i2], c2[i3], c2[i4]});

            int p = bm / mp;
            leafPlaneLoad[laId * P + p]++;
            leafPlaneLoad[lbId * P + p]++;

            {
                int ss = p * sp;
                int bestA = INT_MAX;
                for (int sl = 0; sl < sp; ++sl)
                    bestA = min(bestA, c1[il(f.ga, f.la, ss + sl)]);
                leafPlaneMin[laId * P + p] = bestA;
            }
            {
                int ss = p * sp;
                int bestB = INT_MAX;
                for (int sl = 0; sl < sp; ++sl)
                    bestB = min(bestB, c1[il(f.gb, f.lb, ss + sl)]);
                leafPlaneMin[lbId * P + p] = bestB;
            }
        }

        if (!ok)
            continue;

        for (int m = 0; m < M; ++m) {
            for (int u = 0; u < R; ++u) {
                if (cur[m][u] == -1) {
                    int ov = prv[m][u];
                    if (ov != -1 && cur[m][ov] == -1) {
                        cur[m][u] = ov;
                        cur[m][ov] = u;
                    }
                }
            }
        }

        return true;
    }

    return false;
}

static bool try_construct_conf1(const vector<F> &fs,
        const vector<vector<int>> &prv,
        vector<vector<int>> &cur, vector<Rt> &crt,
        double timeBudget, int &outMx) {
    const int Q = (int)fs.size();
    if (Q == 0) {
        outMx = 0;
        return true;
    }

    const clock_t t0 = clock();
    const int totalCap = P * mp * (R / 2);
    const bool saturated = (Q + 64 >= totalCap);
    const int maxAttempts = saturated ? 80 : 10;

    const int leafN = N * L;
    const int grpCap = mp * sp * K;

    vector<int> leafOcc(leafN, 0);
    for (auto &f : fs) {
        leafOcc[leafId(f.ga, f.la)]++;
        leafOcc[leafId(f.gb, f.lb)]++;
    }

    vector<int> ord(Q);
    iota(ord.begin(), ord.end(), 0);
    sort(ord.begin(), ord.end(), [&](int a, int b) {
            const F &x = fs[a];
            const F &y = fs[b];
            int px = leafOcc[leafId(x.ga, x.la)] + leafOcc[leafId(x.gb, x.lb)];
            int py = leafOcc[leafId(y.ga, y.la)] + leafOcc[leafId(y.gb, y.lb)];
            return px > py;
            });

    for (int attempt = 0; attempt < maxAttempts; ++attempt) {
        if ((double)(clock() - t0) / CLOCKS_PER_SEC > timeBudget)
            break;

        vector<int> flowPlane(Q, -1);
        vector<int> leafPlaneUsed(leafN * P, 0);
        vector<int> grpPlaneUsed(N * P, 0);
        vector<int> planeUsed(P, 0);
        int planeCap = mp * (R / 2);

        if (attempt) {
            for (int i = 0; i < Q;) {
                int j = i;
                const F &x = fs[ord[i]];
                int px = leafOcc[leafId(x.ga, x.la)] + leafOcc[leafId(x.gb, x.lb)];
                while (j < Q) {
                    const F &y = fs[ord[j]];
                    int py = leafOcc[leafId(y.ga, y.la)] + leafOcc[leafId(y.gb, y.lb)];
                    if (py != px)
                        break;
                    ++j;
                }
                shuffle(ord.begin() + i, ord.begin() + j, rng);
                i = j;
            }
        }

        bool ok = true;
        for (int idx : ord) {
            const F &f = fs[idx];
            int la = leafId(f.ga, f.la);
            int lb = leafId(f.gb, f.lb);

            int bestP = -1;
            int bestKey = -1;

            for (int p = 0; p < P; ++p) {
                int ua = la * P + p;
                int ub = lb * P + p;
                if (leafPlaneUsed[ua] >= sp)
                    continue;
                if (leafPlaneUsed[ub] >= sp)
                    continue;
                if (grpPlaneUsed[f.ga * P + p] >= grpCap)
                    continue;
                if (grpPlaneUsed[f.gb * P + p] >= grpCap)
                    continue;
                if (planeUsed[p] >= planeCap)
                    continue;

                int sl = min(sp - leafPlaneUsed[ua], sp - leafPlaneUsed[ub]);
                int sg = min(grpCap - grpPlaneUsed[f.ga * P + p],
                        grpCap - grpPlaneUsed[f.gb * P + p]);
                int spn = planeCap - planeUsed[p];
                int key = (min(sl, sg) << 20) + spn;
                if (attempt == 1)
                    key += (rng() & 1023);
                if (key > bestKey) {
                    bestKey = key;
                    bestP = p;
                }
            }

            if (bestP == -1) {
                ok = false;
                break;
            }

            flowPlane[idx] = bestP;
            leafPlaneUsed[la * P + bestP]++;
            leafPlaneUsed[lb * P + bestP]++;
            grpPlaneUsed[f.ga * P + bestP]++;
            grpPlaneUsed[f.gb * P + bestP]++;
            planeUsed[bestP]++;
        }

        if (!ok)
            continue;

        cur.assign(M, vector<int>(R, -1));
        crt.assign(Q, Rt{-1, -1, -1, -1, -1});
        vector<vector<unsigned char>> used(M, vector<unsigned char>(R, 0));
        vector<int> oxcLoad(M, 0);
        vector<int> c1Track(N * L * S, 0);
        vector<int> c2Track(N * S * M * K, 0);
        int curMx = 0;

        vector<unsigned int> leafMask(leafN * P, 0);
        unsigned int full = (sp >= 32) ? 0xFFFFFFFFu : ((1u << sp) - 1u);
        for (int i = 0; i < leafN * P; ++i)
            leafMask[i] = full;

        vector<vector<int>> planeMOrd(P);
        for (int p = 0; p < P; ++p) {
            planeMOrd[p].resize(mp);
            iota(planeMOrd[p].begin(), planeMOrd[p].end(), 0);
            shuffle(planeMOrd[p].begin(), planeMOrd[p].end(), rng);
        }

        for (int idx : ord) {
            const F &f = fs[idx];
            int p = flowPlane[idx];
            int la = leafId(f.ga, f.la);
            int lb = leafId(f.gb, f.lb);

            unsigned int ma = leafMask[la * P + p];
            unsigned int mb = leafMask[lb * P + p];
            if (!ma || !mb) {
                ok = false;
                break;
            }

            int ms = p * mp;
            int me = ms + mp;

            int bestM = -1, bestKa = -1, bestKb = -1;
            int bestU = -1, bestV = -1;
            int bestSaL = -1, bestSbL = -1;
            int bestReuse = -1;
            int bestLoad = INT_MAX;

            int ca[32], cb[32];
            int na = 0, nb = 0;
            for (int s = 0; s < sp; ++s) {
                if (ma & (1u << s))
                    ca[na++] = s;
                if (mb & (1u << s))
                    cb[nb++] = s;
            }
            for (int t = 0; t < na; ++t) {
                int j = (int)(rng() % (unsigned)(t + 1));
                swap(ca[t], ca[j]);
            }
            for (int t = 0; t < nb; ++t) {
                int j = (int)(rng() % (unsigned)(t + 1));
                swap(cb[t], cb[j]);
            }
            int limA = min(na, 6);
            int limB = min(nb, 6);

            auto &mOrd = planeMOrd[p];
            int off = (int)(rng() % (unsigned)mp);

            for (int ia = 0; ia < limA; ++ia) {
                int sa_l = ca[ia];
                int sa = p * sp + sa_l;
                for (int ib = 0; ib < limB; ++ib) {
                    int sb_l = cb[ib];
                    int sb = p * sp + sb_l;

                    for (int t = 0; t < mp; ++t) {
                        int m = ms + mOrd[(off + t) % mp];
                        if (oxcLoad[m] > bestLoad && bestReuse >= 1)
                            continue;

                        for (int ka = 0; ka < K; ++ka) {
                            int u = gp(f.ga, sa, ka);
                            if (used[m][u])
                                continue;
                            for (int kb = 0; kb < K; ++kb) {
                                int v = gp(f.gb, sb, kb);
                                if (u == v)
                                    continue;
                                if (used[m][v])
                                    continue;
                                if (cur[m][u] != -1 || cur[m][v] != -1)
                                    continue;

                                int reuse = (prv[m][u] == v);
                                int load = oxcLoad[m];
                                if (reuse > bestReuse ||
                                        (reuse == bestReuse && load < bestLoad)) {
                                    bestReuse = reuse;
                                    bestLoad = load;
                                    bestM = m;
                                    bestKa = ka;
                                    bestKb = kb;
                                    bestU = u;
                                    bestV = v;
                                    bestSaL = sa_l;
                                    bestSbL = sb_l;
                                }
                            }
                        }
                    }
                }
            }

            if (bestM == -1) {
                const int portSpan = sp * K;
                if (portSpan <= 8) {
                    int a0 = f.ga * portSpan;
                    int a1 = a0 + portSpan;
                    int b0 = f.gb * portSpan;
                    int b1 = b0 + portSpan;

                    for (int t = 0; t < mp; ++t) {
                        int m = ms + mOrd[(off + t) % mp];
                        if (oxcLoad[m] > bestLoad && bestReuse >= 1)
                            continue;

                        for (int u = a0; u < a1; ++u) {
                            int s_local = (u - a0) / K;
                            if (!(ma & (1u << s_local)))
                                continue;
                            if (used[m][u])
                                continue;
                            if (cur[m][u] != -1)
                                continue;

                            for (int v = b0; v < b1; ++v) {
                                int t_local = (v - b0) / K;
                                if (!(mb & (1u << t_local)))
                                    continue;
                                if (u == v)
                                    continue;
                                if (used[m][v])
                                    continue;
                                if (cur[m][v] != -1)
                                    continue;

                                int reuse = (prv[m][u] == v);
                                int load = oxcLoad[m];
                                if (reuse > bestReuse ||
                                        (reuse == bestReuse && load < bestLoad)) {
                                    bestReuse = reuse;
                                    bestLoad = load;
                                    bestM = m;
                                    bestKa = (u - a0) % K;
                                    bestKb = (v - b0) % K;
                                    bestU = u;
                                    bestV = v;
                                    bestSaL = s_local;
                                    bestSbL = t_local;
                                }
                            }
                        }
                    }
                }
            }

            if (bestM == -1) {
                ok = false;
                break;
            }

            leafMask[la * P + p] &= ~(1u << bestSaL);
            leafMask[lb * P + p] &= ~(1u << bestSbL);

            used[bestM][bestU] = 1;
            used[bestM][bestV] = 1;
            cur[bestM][bestU] = bestV;
            cur[bestM][bestV] = bestU;
            oxcLoad[bestM]++;
            int sa = p * sp + bestSaL;
            int sb = p * sp + bestSbL;
            crt[f.id] = {sa, bestKa, bestM, sb, bestKb};
            int i1 = il(f.ga, f.la, sa);
            int i2 = il(f.gb, f.lb, sb);
            int i3 = is(f.ga, sa, bestM, bestKa);
            int i4 = is(f.gb, sb, bestM, bestKb);
            c1Track[i1]++;
            c1Track[i2]++;
            c2Track[i3]++;
            c2Track[i4]++;
            curMx = max({curMx, c1Track[i1], c1Track[i2], c2Track[i3], c2Track[i4]});
        }

        if (!ok)
            continue;

        outMx = curMx;
        for (int m = 0; m < M; ++m) {
            for (int u = 0; u < R; ++u) {
                if (cur[m][u] == -1) {
                    int ov = prv[m][u];
                    if (ov != -1 && cur[m][ov] == -1) {
                        cur[m][u] = ov;
                        cur[m][ov] = u;
                    }
                }
            }
        }

        return true;
    }

    return false;
}

int main() {
    ios_base::sync_with_stdio(0);
    cin.tie(0);

    if (!(cin >> N >> S >> L >> M >> K >> P))
        return 0;

    sp = max(1, S / P);
    mp = max(1, M / P);
    R = max(1, N * sp * K);

    uint64_t baseHash = 0x1234567890abcdefull;
    hash_combine_u64(baseHash, (uint64_t)N);
    hash_combine_u64(baseHash, (uint64_t)S);
    hash_combine_u64(baseHash, (uint64_t)L);
    hash_combine_u64(baseHash, (uint64_t)M);
    hash_combine_u64(baseHash, (uint64_t)K);
    hash_combine_u64(baseHash, (uint64_t)P);

    vector<vector<int>> prv(M, vector<int>(R, -1));
    double rat = (double)(mp * K) / L;
    mx1 = N * L * S + 100;
    mx2 = N * S * M * K + 100;

    const clock_t allSt = clock();
    const double totalBudget = 4.98;

    for (int q = 0; q < 5; ++q) {
        int Q;
        if (!(cin >> Q))
            break;

        double elapsedAll = (double)(clock() - allSt) / CLOCKS_PER_SEC;
        double remainingAll = totalBudget - elapsedAll;
        int qLeft = 5 - q;
        if (remainingAll < 0.02)
            remainingAll = 0.02;
        double queryBudget = time_lim;
        double maxAllowed = (remainingAll / qLeft) * 0.98;
        if (queryBudget > maxAllowed)
            queryBudget = maxAllowed;
        if (queryBudget < 0.02)
            queryBudget = 0.02;

        const clock_t qSt = clock();

        vector<F> fs(Q);
        uint64_t qHash = baseHash;
        hash_combine_u64(qHash, (uint64_t)(q + 1));
        hash_combine_u64(qHash, (uint64_t)Q);
        for (int i = 0; i < Q; ++i) {
            fs[i].id = i;
            cin >> fs[i].ga >> fs[i].la >> fs[i].gb >> fs[i].lb;
            uint64_t pack = 0;
            pack = pack * 1315423911u + (uint64_t)fs[i].ga;
            pack = pack * 1315423911u + (uint64_t)fs[i].la;
            pack = pack * 1315423911u + (uint64_t)fs[i].gb;
            pack = pack * 1315423911u + (uint64_t)fs[i].lb;
            hash_combine_u64(qHash, pack);
        }

        {
            uint64_t s = splitmix64(qHash ^ (uint64_t)seed);
            uint32_t s1 = (uint32_t)s;
            uint32_t s2 = (uint32_t)(s >> 32);
            seed_seq seq{(uint32_t)seed, s1, s2, (uint32_t)(s1 ^ (s2 * 0x9e3779b9u))};
            rng.seed(seq);
        }

        vector<int> prefPlane(Q, 0);
        const bool usePlanePref = (P > 1) && (Q >= 2000);
        if (usePlanePref) {
            const int leafN = N * L;
            vector<int> leafOcc(leafN, 0);
            for (auto &f : fs) {
                leafOcc[leafId(f.ga, f.la)]++;
                leafOcc[leafId(f.gb, f.lb)]++;
            }

            vector<int> ordp(Q);
            iota(ordp.begin(), ordp.end(), 0);
            sort(ordp.begin(), ordp.end(), [&](int a, int b) {
                    const F &x = fs[a];
                    const F &y = fs[b];
                    int px = leafOcc[leafId(x.ga, x.la)] + leafOcc[leafId(x.gb, x.lb)];
                    int py = leafOcc[leafId(y.ga, y.la)] + leafOcc[leafId(y.gb, y.lb)];
                    return px > py;
                    });

            vector<int> leafPlaneEnds(leafN * P, 0);
            vector<int> grpPlaneEnds(N * P, 0);
            vector<int> planeEnds(P, 0);

            for (int idx : ordp) {
                const F &f = fs[idx];
                int la = leafId(f.ga, f.la);
                int lb = leafId(f.gb, f.lb);

                int bestP = 0;
                int bestKey = INT_MAX;
                int bestTie = INT_MAX;
                for (int p = 0; p < P; ++p) {
                    int k1 = leafPlaneEnds[la * P + p];
                    int k2 = leafPlaneEnds[lb * P + p];
                    int k3 = grpPlaneEnds[f.ga * P + p];
                    int k4 = grpPlaneEnds[f.gb * P + p];
                    int k5 = planeEnds[p];
                    int key = max({k1, k2, k3, k4, k5});
                    int tie = k1 + k2 + k3 + k4 + k5;
                    if (key < bestKey || (key == bestKey && tie < bestTie) ||
                            (key == bestKey && tie == bestTie && (rng() & 1))) {
                        bestKey = key;
                        bestTie = tie;
                        bestP = p;
                    }
                }
                prefPlane[idx] = bestP;
                leafPlaneEnds[la * P + bestP]++;
                leafPlaneEnds[lb * P + bestP]++;
                grpPlaneEnds[f.ga * P + bestP]++;
                grpPlaneEnds[f.gb * P + bestP]++;
                planeEnds[bestP] += 2;
            }
        }

        double bscr = -1e18;
        vector<vector<int>> bconf;
        vector<Rt> brt;
        int bscrMx = INT_MAX;

        vector<vector<Cand>> pcand(N * N);
        for (int m = 0; m < M; ++m) {
            int p = m / mp;
            for (int u = 0; u < R; ++u) {
                int v = prv[m][u];
                if (v == -1 || u >= v)
                    continue;
                int ga, sa_l, ka;
                int gb, sb_l, kb;
                dec_port(u, ga, sa_l, ka);
                dec_port(v, gb, sb_l, kb);
                if (ga == gb)
                    continue;
                int sa = p * sp + sa_l;
                int sb = p * sp + sb_l;
                if (ga < gb)
                    pcand[ga * N + gb].push_back({m, sa, ka, sb, kb});
                else
                    pcand[gb * N + ga].push_back({m, sb, kb, sa, ka});
            }
        }

        {
            vector<vector<int>> conf1;
            vector<Rt> rt1;
            const int totalCap = P * mp * (R / 2);
            const bool saturated = (Q + 64 >= totalCap);
            double conf1Budget = min(0.20, queryBudget * 0.35);
            if (saturated)
                conf1Budget = min(conf1Budget, 0.03);
            int conf1Mx = 0;
            if (conf1Budget >= 0.02 &&
                    try_construct_conf1(fs, prv, conf1, rt1, conf1Budget, conf1Mx)) {
                int adj = 0;
                for (int m = 0; m < M; ++m) {
                    for (int u = 0; u < R; ++u) {
                        int ov = prv[m][u];
                        int nv = conf1[m][u];
                        if (ov != -1 && u < ov && nv != ov)
                            adj++;
                        if (nv != -1 && u < nv && ov != nv)
                            adj++;
                    }
                }
                int actualMx = max(1, conf1Mx);
                double sc1 = 1000.0 / (actualMx * rat);
                double sc2 = 300.0 * (1.0 - (double)adj / (M * R));
                bscr = sc1 + sc2;
                bconf.swap(conf1);
                brt.swap(rt1);
                bscrMx = actualMx;
            }
        }

        if (bscrMx > 1) {
            int lb = compute_lower_bound(fs);

            double capBudget = min(0.10, queryBudget * 0.18);
            int mxCap = 0;
            vector<vector<int>> confCap;
            vector<Rt> rtCap;

            for (int cap = lb; cap <= lb + 2; ++cap) {
                if (cap >= bscrMx)
                    break;
                if (capBudget < 0.02)
                    break;

                double tBudget = capBudget;
                if (try_construct_cap(fs, prv, confCap, rtCap, cap, tBudget, mxCap)) {
                    int adj = 0;
                    for (int m = 0; m < M; ++m) {
                        for (int u = 0; u < R; ++u) {
                            int ov = prv[m][u];
                            int nv = confCap[m][u];
                            if (ov != -1 && u < ov && nv != ov)
                                adj++;
                            if (nv != -1 && u < nv && ov != nv)
                                adj++;
                        }
                    }

                    double sc1 = (mxCap > 0) ? (1000.0 / (mxCap * rat)) : 0;
                    double sc2 = 300.0 * (1.0 - (double)adj / (M * R));
                    double tot = sc1 + sc2;
                    if (bconf.empty() || tot > bscr) {
                        bscr = tot;
                        bconf = confCap;
                        brt = rtCap;
                        bscrMx = mxCap;
                    }

                    if (mxCap == lb)
                        break;
                }
            }

            if (bscrMx < INT_MAX && bscrMx - 1 >= lb) {
                int target = bscrMx - 1;
                double tBudget = min(0.08, queryBudget * 0.14);
                if (tBudget >= 0.02) {
                    if (try_construct_cap(fs, prv, confCap, rtCap, target, tBudget, mxCap)) {
                        int adj = 0;
                        for (int m = 0; m < M; ++m) {
                            for (int u = 0; u < R; ++u) {
                                int ov = prv[m][u];
                                int nv = confCap[m][u];
                                if (ov != -1 && u < ov && nv != ov)
                                    adj++;
                                if (nv != -1 && u < nv && ov != nv)
                                    adj++;
                            }
                        }
                        double sc1 = (mxCap > 0) ? (1000.0 / (mxCap * rat)) : 0;
                        double sc2 = 300.0 * (1.0 - (double)adj / (M * R));
                        double tot = sc1 + sc2;
                        if (bconf.empty() || tot > bscr) {
                            bscr = tot;
                            bconf = confCap;
                            brt = rtCap;
                            bscrMx = mxCap;
                        }
                    }
                }
            }
        }

        vector<int> c1(mx1), c2(mx2);
        int it = 0;
        clock_t st = qSt;

        vector<vector<Cand>> ccand(N * N);
        vector<int> ccver(N * N, -1);
        int ccit = 0;

        int stuckCount = 0;
        int lastBestMx = INT_MAX;

        while (true) {
            double elapsed = (double)(clock() - st) / CLOCKS_PER_SEC;
            if (elapsed > queryBudget)
                break;
            if (it++ > m_iter)
                break;

            int hard = hard_base;
            if (bscrMx >= 6)
                hard = 1500;
            if (bscrMx >= 8)
                hard = 2500;

            if (it > 500 && bscrMx == lastBestMx) {
                stuckCount++;
                if (stuckCount >= 100) {
                    uint64_t alt =
                        splitmix64(qHash ^ (uint64_t)(it * 0x9e3779b97f4a7c15ull));
                    rng.seed((uint32_t)alt);
                    stuckCount = 0;
                }
            } else {
                lastBestMx = bscrMx;
                stuckCount = 0;
            }

            ++ccit;

            vector<vector<int>> cur(M, vector<int>(R, -1));
            fill(c1.begin(), c1.end(), 0);
            fill(c2.begin(), c2.end(), 0);
            int mx = 0;

            vector<int> ord(Q);
            iota(ord.begin(), ord.end(), 0);
            
            int strat = it % 4;
            if (strat == 0) {
                shuffle(ord.begin(), ord.end(), rng);
            } else if (strat == 1) {
                const int leafN = N * L;
                vector<int> leafOcc(leafN, 0);
                vector<int> gpDemand(N * N, 0);
                for (auto &f : fs) {
                    leafOcc[leafId(f.ga, f.la)]++;
                    leafOcc[leafId(f.gb, f.lb)]++;
                    gpDemand[f.ga * N + f.gb]++;
                }
                sort(ord.begin(), ord.end(), [&](int a, int b) {
                    const F &x = fs[a];
                    const F &y = fs[b];
                    int lx = leafOcc[leafId(x.ga, x.la)] + leafOcc[leafId(x.gb, x.lb)];
                    int ly = leafOcc[leafId(y.ga, y.la)] + leafOcc[leafId(y.gb, y.lb)];
                    int gx = gpDemand[x.ga * N + x.gb];
                    int gy = gpDemand[y.ga * N + y.gb];
                    int px = lx * 2 + gx;
                    int py = ly * 2 + gy;
                    return px > py;
                });
                for (int i = 0; i < Q;) {
                    int j = i + 1;
                    while (j < Q) {
                        const F &x = fs[ord[i]];
                        const F &y = fs[ord[j]];
                        int lx = leafOcc[leafId(x.ga, x.la)] + leafOcc[leafId(x.gb, x.lb)];
                        int ly = leafOcc[leafId(y.ga, y.la)] + leafOcc[leafId(y.gb, y.lb)];
                        if (lx != ly) break;
                        ++j;
                    }
                    shuffle(ord.begin() + i, ord.begin() + j, rng);
                    i = j;
                }
            } else if (strat == 2) {
                reverse(ord.begin(), ord.end());
                for (int i = 0; i < min(Q, 50); ++i) {
                    int j = (int)(rng() % (unsigned)Q);
                    swap(ord[i], ord[j]);
                }
            } else {
                vector<vector<int>> gpFlows(N * N);
                for (int i = 0; i < Q; ++i) {
                    gpFlows[fs[i].ga * N + fs[i].gb].push_back(i);
                }
                for (auto &v : gpFlows)
                    shuffle(v.begin(), v.end(), rng);
                vector<int> gpIdx(N * N, 0);
                ord.clear();
                bool progress = true;
                while (progress) {
                    progress = false;
                    for (int gp = 0; gp < N * N; ++gp) {
                        if (gpIdx[gp] < (int)gpFlows[gp].size()) {
                            ord.push_back(gpFlows[gp][gpIdx[gp]++]);
                            progress = true;
                        }
                    }
                }
            }

            vector<Rt> crt(Q);
            bool ok = true;

            for (int i : ord) {
                F &f = fs[i];
                int bestNmx = INT_MAX;
                int bestDc = INT_MAX;
                int bestFmx = INT_MAX;
                int bestSum = INT_MAX;
                int bm = -1, bsa = -1, bka = -1, bsb = -1, bkb = -1, bu = -1, bv = -1;
                bool fnd = 0;
                bool skip_rand = false;

                auto better = [&](int nmx, int dc, int fmx, int sumV) -> bool {
                    if (!fnd)
                        return true;
                    if (nmx != bestNmx)
                        return nmx < bestNmx;
                    if (dc != bestDc)
                        return dc < bestDc;
                    if (fmx != bestFmx)
                        return fmx < bestFmx;
                    if (sumV != bestSum)
                        return sumV < bestSum;
                    return (rng() & 1) != 0;
                };

                {
                    int key = f.ga * N + f.gb;
                    auto &cl = ccand[key];
                    if (ccver[key] != ccit) {
                        cl.clear();
                        ccver[key] = ccit;
                    }
                    if (!cl.empty()) {
                        int lim = min((int)cl.size(), 12);
                        int off = (int)(rng() % (unsigned)cl.size());
                        for (int t = 0; t < lim; ++t) {
                            const Cand &c = cl[(off + t) % (int)cl.size()];
                            int m = c.m, sa = c.sa, ka = c.ka, sb = c.sb, kb = c.kb;
                            int u = gp(f.ga, sa, ka);
                            int v = gp(f.gb, sb, kb);
                            if (u == v)
                                continue;
                            if (cur[m][u] != v || cur[m][v] != u)
                                continue;

                            int v1 = c1[il(f.ga, f.la, sa)] + 1;
                            int v2 = c1[il(f.gb, f.lb, sb)] + 1;
                            int v3 = c2[is(f.ga, sa, m, ka)] + 1;
                            int v4 = c2[is(f.gb, sb, m, kb)] + 1;
                            int fmx = max({v1, v2, v3, v4});
                            int nmx = max(mx, fmx);
                            int dc = 0;
                            int sumV = v1 + v2 + v3 + v4;

                            if (better(nmx, dc, fmx, sumV)) {
                                bestNmx = nmx;
                                bestDc = dc;
                                bestFmx = fmx;
                                bestSum = sumV;
                                bm = m;
                                bsa = sa;
                                bka = ka;
                                bsb = sb;
                                bkb = kb;
                                bu = u;
                                bv = v;
                                fnd = 1;

                                if (dc == 0 && nmx == mx) {
                                    skip_rand = true;
                                    break;
                                }
                            }
                        }
                    }
                }

                {
                    auto &cl = pcand[f.ga * N + f.gb];
                    if (!cl.empty()) {
                        int lim = min((int)cl.size(), 24);
                        int off = (int)(rng() % (unsigned)cl.size());
                        for (int t = 0; t < lim; ++t) {
                            const Cand &c = cl[(off + t) % (int)cl.size()];
                            int m = c.m, sa = c.sa, ka = c.ka, sb = c.sb, kb = c.kb;
                            int u = gp(f.ga, sa, ka);
                            int v = gp(f.gb, sb, kb);
                            if (u == v)
                                continue;
                            if (cur[m][u] != -1 && cur[m][u] != v)
                                continue;
                            if (cur[m][v] != -1 && cur[m][v] != u)
                                continue;

                            int dc = 0;
                            if (cur[m][u] == -1) {
                                if (prv[m][u] != v)
                                    dc++;
                                if (prv[m][u] != -1 && prv[m][u] != v)
                                    dc++;
                                if (prv[m][v] != -1 && prv[m][v] != u)
                                    dc++;
                            }

                            int v1 = c1[il(f.ga, f.la, sa)] + 1;
                            int v2 = c1[il(f.gb, f.lb, sb)] + 1;
                            int v3 = c2[is(f.ga, sa, m, ka)] + 1;
                            int v4 = c2[is(f.gb, sb, m, kb)] + 1;
                            int fmx = max({v1, v2, v3, v4});
                            int nmx = max(mx, fmx);
                            int sumV = v1 + v2 + v3 + v4;
                            if (better(nmx, dc, fmx, sumV)) {
                                bestNmx = nmx;
                                bestDc = dc;
                                bestFmx = fmx;
                                bestSum = sumV;
                                bm = m;
                                bsa = sa;
                                bka = ka;
                                bsb = sb;
                                bkb = kb;
                                bu = u;
                                bv = v;
                                fnd = 1;

                                if (dc == 0 && nmx == mx) {
                                    skip_rand = true;
                                    break;
                                }
                            }
                        }
                    }
                }

                if (!skip_rand) {
                    vector<int> ps(P);
                    iota(ps.begin(), ps.end(), 0);
                    if (usePlanePref) {
                        int pp = prefPlane[i];
                        if (pp < 0)
                            pp = 0;
                        if (pp >= P)
                            pp = P - 1;
                        swap(ps[0], ps[pp]);
                        shuffle(ps.begin() + 1, ps.end(), rng);
                    } else {
                        shuffle(ps.begin(), ps.end(), rng);
                    }

                    int chk = 0;
                    for (int p : ps) {
                        int ms = p * mp, me = ms + mp;
                        int ss = p * sp, se = ss + sp;

                        vector<int> m_ord(mp);
                        vector<pair<int, int>> sa_pair(sp), sb_pair(sp);
                        iota(m_ord.begin(), m_ord.end(), 0);
                        
                        for(int s=0; s<sp; ++s) {
                            sa_pair[s] = {c1[il(f.ga, f.la, ss + s)], s};
                            sb_pair[s] = {c1[il(f.gb, f.lb, ss + s)], s};
                        }
                        
                        shuffle(m_ord.begin(), m_ord.end(), rng);
                        sort(sa_pair.begin(), sa_pair.end());
                        sort(sb_pair.begin(), sb_pair.end());
                        
                        int p_lim = min(sp, 6);
                        if (p_lim > 1) {
                            shuffle(sa_pair.begin(), sa_pair.begin() + p_lim, rng);
                            shuffle(sb_pair.begin(), sb_pair.begin() + p_lim, rng);
                        }

                        for (int mo : m_ord) {
                            int m = ms + mo;
                            for (auto &pa : sa_pair) {
                                int sao = pa.second;
                                int sa = ss + sao;
                                for (int ka = 0; ka < K; ++ka) {
                                    int u = gp(f.ga, sa, ka);

                                    for (auto &pb : sb_pair) {
                                        int sbo = pb.second;
                                        int sb = ss + sbo;
                                        for (int kb = 0; kb < K; ++kb) {
                                            int v = gp(f.gb, sb, kb);

                                            chk++;

                                            if (cur[m][u] != -1 && cur[m][u] != v)
                                                continue;
                                            if (cur[m][v] != -1 && cur[m][v] != u)
                                                continue;
                                            if (u == v)
                                                continue;

                                            int dc = 0;
                                            if (cur[m][u] == -1) {
                                                if (prv[m][u] != v)
                                                    dc++;
                                                if (prv[m][u] != -1 && prv[m][u] != v)
                                                    dc++;
                                                if (prv[m][v] != -1 && prv[m][v] != u)
                                                    dc++;
                                            }
                                            int v1 = c1[il(f.ga, f.la, sa)] + 1;
                                            int v2 = c1[il(f.gb, f.lb, sb)] + 1;
                                            int v3 = c2[is(f.ga, sa, m, ka)] + 1;
                                            int v4 = c2[is(f.gb, sb, m, kb)] + 1;

                                            int fmx = max({v1, v2, v3, v4});
                                            int nmx = max(mx, fmx);
                                            int sumV = v1 + v2 + v3 + v4;
                                            if (better(nmx, dc, fmx, sumV)) {
                                                bestNmx = nmx;
                                                bestDc = dc;
                                                bestFmx = fmx;
                                                bestSum = sumV;
                                                bm = m;
                                                bsa = sa;
                                                bka = ka;
                                                bsb = sb;
                                                bkb = kb;
                                                bu = u;
                                                bv = v;
                                                fnd = 1;

                                                if (dc == 0 && nmx == mx)
                                                    goto done_search;

                                                if (dc == 0 && nmx == mx && chk > early)
                                                    goto done_search;
                                            }

                                            if (chk > hard)
                                                goto done_search;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }done_search:;
                if (fnd) {
                    bool newConn = (cur[bm][bu] == -1);
                    cur[bm][bu] = bv;
                    cur[bm][bv] = bu;
                    crt[f.id] = {bsa, bka, bm, bsb, bkb};

                    if (newConn) {
                        int key = f.ga * N + f.gb;
                        auto &cl = ccand[key];
                        if (ccver[key] != ccit) {
                            cl.clear();
                            ccver[key] = ccit;
                        }
                        if ((int)cl.size() < 32)
                            cl.push_back({bm, bsa, bka, bsb, bkb});
                    }

                    int i1 = il(f.ga, f.la, bsa);
                    int i2 = il(f.gb, f.lb, bsb);
                    int i3 = is(f.ga, bsa, bm, bka);
                    int i4 = is(f.gb, bsb, bm, bkb);

                    c1[i1]++;
                    c1[i2]++;
                    c2[i3]++;
                    c2[i4]++;
                    mx = max({mx, c1[i1], c1[i2], c2[i3], c2[i4]});
                } else {
                    ok = false;
                    break;
                }
            }

            if (!ok)
                continue;

            if ((it % 5 == 0) && mx >= 2 && Q <= 5000 && mp * sp * sp * K * K <= 2000) {
                vector<int> mxFlows;
                for (int i = 0; i < Q; ++i) {
                    const Rt &r = crt[i];
                    const F &f = fs[i];
                    int v1 = c1[il(f.ga, f.la, r.sa)];
                    int v2 = c1[il(f.gb, f.lb, r.sb)];
                    int v3 = c2[is(f.ga, r.sa, r.m, r.ka)];
                    int v4 = c2[is(f.gb, r.sb, r.m, r.kb)];
                    if (max({v1, v2, v3, v4}) == mx)
                        mxFlows.push_back(i);
                }
                
                shuffle(mxFlows.begin(), mxFlows.end(), rng);
                int tryLimit = min((int)mxFlows.size(), 30);
                
                for (int t = 0; t < tryLimit; ++t) {
                    int i = mxFlows[t];
                    const F &f = fs[i];
                    Rt &r = crt[i];
                    
                    int oldSa = r.sa, oldKa = r.ka, oldM = r.m, oldSb = r.sb, oldKb = r.kb;
                    int oldU = gp(f.ga, oldSa, oldKa);
                    int oldV = gp(f.gb, oldSb, oldKb);
                    
                    c1[il(f.ga, f.la, oldSa)]--;
                    c1[il(f.gb, f.lb, oldSb)]--;
                    c2[is(f.ga, oldSa, oldM, oldKa)]--;
                    c2[is(f.gb, oldSb, oldM, oldKb)]--;
                    
                    int p = oldM / mp;
                    int ms = p * mp;
                    int ss = p * sp;
                    
                    int bestNmx = mx;
                    int bestSa = -1, bestKa = -1, bestM = -1, bestSb = -1, bestKb = -1;
                    
                    int oxcLimit = min(mp, 4);
                    for (int mo = 0; mo < oxcLimit; ++mo) {
                        int m = ms + (oldM - ms + mo) % mp;
                        for (int saL = 0; saL < sp; ++saL) {
                            int sa = ss + saL;
                            for (int ka = 0; ka < K; ++ka) {
                                int u = gp(f.ga, sa, ka);
                                if (cur[m][u] != -1 && !(m == oldM && u == oldU)) continue;
                                
                                for (int sbL = 0; sbL < sp; ++sbL) {
                                    int sb = ss + sbL;
                                    for (int kb = 0; kb < K; ++kb) {
                                        int v = gp(f.gb, sb, kb);
                                        if (u == v) continue;
                                        if (cur[m][v] != -1 && !(m == oldM && v == oldV)) continue;
                                        
                                        int v1 = c1[il(f.ga, f.la, sa)] + 1;
                                        int v2 = c1[il(f.gb, f.lb, sb)] + 1;
                                        int v3 = c2[is(f.ga, sa, m, ka)] + 1;
                                        int v4 = c2[is(f.gb, sb, m, kb)] + 1;
                                        int fmx = max({v1, v2, v3, v4});
                                        
                                        if (fmx < bestNmx) {
                                            bestNmx = fmx;
                                            bestSa = sa; bestKa = ka; bestM = m;
                                            bestSb = sb; bestKb = kb;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    
                    if (bestSa != -1 && bestNmx < mx - 1) {
                        if (cur[oldM][oldU] == oldV) {
                            cur[oldM][oldU] = -1;
                            cur[oldM][oldV] = -1;
                        }
                        int newU = gp(f.ga, bestSa, bestKa);
                        int newV = gp(f.gb, bestSb, bestKb);
                        cur[bestM][newU] = newV;
                        cur[bestM][newV] = newU;
                        r = {bestSa, bestKa, bestM, bestSb, bestKb};
                        
                        c1[il(f.ga, f.la, bestSa)]++;
                        c1[il(f.gb, f.lb, bestSb)]++;
                        c2[is(f.ga, bestSa, bestM, bestKa)]++;
                        c2[is(f.gb, bestSb, bestM, bestKb)]++;
                    } else {
                        c1[il(f.ga, f.la, oldSa)]++;
                        c1[il(f.gb, f.lb, oldSb)]++;
                        c2[is(f.ga, oldSa, oldM, oldKa)]++;
                        c2[is(f.gb, oldSb, oldM, oldKb)]++;
                    }
                }
                
                mx = 0;
                for (int x : c1) mx = max(mx, x);
                for (int x : c2) mx = max(mx, x);
            }

            for (int m = 0; m < M; ++m) {
                for (int u = 0; u < R; ++u) {
                    if (cur[m][u] == -1) {
                        int ov = prv[m][u];
                        if (ov != -1 && cur[m][ov] == -1) {
                            cur[m][u] = ov;
                            cur[m][ov] = u;
                        }
                    }
                }
            }

            int adj = 0;
            for (int m = 0; m < M; ++m) {
                for (int u = 0; u < R; ++u) {
                    int ov = prv[m][u];
                    int nv = cur[m][u];
                    if (ov != -1 && u < ov && nv != ov)
                        adj++;
                    if (nv != -1 && u < nv && ov != nv)
                        adj++;
                }
            }

            double sc1 = (mx > 0) ? (1000.0 / (mx * rat)) : 0;
            double sc2 = 300.0 * (1.0 - (double)adj / (M * R));
            double tot = sc1 + sc2;

            if (bconf.empty() || tot > bscr) {
                bscr = tot;
                bconf = cur;
                brt = crt;
                bscrMx = mx;
            }
        }

        if (bconf.empty()) {
            bconf.assign(M, vector<int>(R, -1));
            brt.resize(Q);
        }

        prv = bconf;

        for (int m = 0; m < M; ++m) {
            for (int u = 0; u < R; ++u)
                cout << prv[m][u] << (u == R - 1 ? "" : " ");
            cout << "\n";
        }
        for (auto &r : brt)
            cout << r.sa << " " << r.ka << " " << r.m << " " << r.sb << " " << r.kb
                << "\n";
        cout.flush();
    }
    return 0;
}
