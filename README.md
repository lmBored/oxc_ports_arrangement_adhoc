## Example usage

```bash
g++ -O3 -std=c++17 -o score score.cpp

g++ -O3 -std=c++17 -o A_OXC_Ports_Arrangement_Problem A_OXC_Ports_Arrangement_Problem.cpp && for t in 01 02 03 04 05; do echo "Test $t" && ./A_OXC_Ports_Arrangement_Problem < tests_OXC_Ports_Arrangement/$t > out.txt; ./score tests_OXC_Ports_Arrangement/$t out.txt; done

for t in 01 02 03 04 05; ./A_OXC_Ports_Arrangement_Problem < tests_OXC_Ports_Arrangement/$t > out.txt; ./score tests_OXC_Ports_Arrangement/$t out.txt; done

for run in 1 2 3; do echo "Run $run" && ./A_OXC_Ports_Arrangement_Problem < tests_OXC_Ports_Arrangement/04 > out.txt && ./score tests_OXC_Ports_Arrangement/04 out.txt; ./A_OXC_Ports_Arrangement_Problem < tests_OXC_Ports_Arrangement/05 > out.txt && ./score tests_OXC_Ports_Arrangement/05 out.txt; done
```