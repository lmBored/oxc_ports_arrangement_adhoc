#include <bits/stdc++.h>
using namespace std;

int N, S, L, M, K, P;
int spp, mpp, R;

int main(int argc, char* argv[]) {
    ifstream fin(argv[1]);
    ifstream fout(argv[2]);
    fin >> N >> S >> L >> M >> K >> P;

    spp = S / P;
    mpp = M / P;
    if (spp == 0) spp = 1;
    if (mpp == 0) mpp = 1;
    R = N * spp * K;
    if (R == 0) R = 1;

    double conv = (double)(mpp * K) / L;

    const double alpha = 1000.0;
    const double beta = 300.0;

    vector<vector<int>> poxc(M, vector<int>(R, -1));
    double score = 0.0;

    for (int q = 0; q < 5; ++q) {
        int nf;
        fin >> nf;

        vector<int> ga(nf), la(nf), gb(nf), lb(nf);
        for (int i = 0; i < nf; ++i) {
            fin >> ga[i] >> la[i] >> gb[i] >> lb[i];
        }

        vector<vector<int>> oxc(M, vector<int>(R));
        for (int m = 0; m < M; ++m) {
            for (int u = 0; u < R; ++u) {
                fout >> oxc[m][u];
            }
        }

        vector<int> rsA(nf), rkA(nf), rm(nf), rsB(nf), rkB(nf);
        for (int i = 0; i < nf; ++i) {
            fout >> rsA[i] >> rkA[i] >> rm[i] >> rsB[i] >> rkB[i];
        }

        int adj = 0;
        for (int m = 0; m < M; ++m) {
            for (int u = 0; u < R; ++u) {
                int old_v = poxc[m][u];
                int new_v = oxc[m][u];

                if (old_v != -1 && u < old_v) {
                    if (oxc[m][u] != old_v) {
                        adj++;
                    }
                }

                if (new_v != -1 && u < new_v) {
                    if (poxc[m][u] != new_v) {
                        adj++;
                    }
                }
            }
        }

        map<tuple<int,int,int>, int> leaf_spine_count;
        map<tuple<int,int,int,int>, int> spine_oxc_count;

        int max_conflict = 0;
        for (int i = 0; i < nf; ++i) {
            int fga = ga[i], fla = la[i], fgb = gb[i], flb = lb[i];
            int sA = rsA[i], kA = rkA[i], m = rm[i], sB = rsB[i], kB = rkB[i];

            leaf_spine_count[{fga, fla, sA}]++;
            max_conflict = max(max_conflict, leaf_spine_count[{fga, fla, sA}]);

            leaf_spine_count[{fgb, flb, sB}]++;
            max_conflict = max(max_conflict, leaf_spine_count[{fgb, flb, sB}]);

            spine_oxc_count[{fga, sA, m, kA}]++;
            max_conflict = max(max_conflict, spine_oxc_count[{fga, sA, m, kA}]);

            spine_oxc_count[{fgb, sB, m, kB}]++;
            max_conflict = max(max_conflict, spine_oxc_count[{fgb, sB, m, kB}]);
        }

        double conflict_score = 0;
        if (max_conflict > 0) {
            conflict_score = alpha / (max_conflict * conv);
        }
        double adjust_pct = (double)adj / (M * R);
        double adjust_score = beta * (1.0 - adjust_pct);
        double query_score = conflict_score + adjust_score;

        score += query_score;

        cerr << "Query " << (q+1) << ": max_conflict=" << max_conflict
            << " (" << (100.0 * adjust_pct) << "% adj)"
            << ", adj=" << adj
            << ", conflict_score=" << conflict_score
            << ", adjust_score=" << adjust_score
            << ", query_score=" << query_score << endl;

        poxc = oxc;
    }

    cout << "Total Score: " << score << endl;
    cerr << "Convergence ratio: " << conv << ", M*R=" << M*R << endl;

    return 0;
}
