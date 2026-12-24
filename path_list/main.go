// Proposition 5.1 and Example 2.6: the hamiltonian paths of GP(n,2) from y, listed one by one.
//
// Usage, from the folder that contains path_list:
//
//	go -C path_list run . N [N ...]     null pairs and bad pairs of GP(N,2)
//	go -C path_list run . example Y     Example 2.6 and Figure 2; Y is u0 (the example) or v0
//
// For y = u_0, v_0 and every x != y, one line "six ..." gives the numbers pi_e(y,x) of hamiltonian
// paths from y to x with last edge e, and l_e(y,x) of spanning lollipops with end y and branch
// vertex x that arrive at x by e. The edge e is given by its other end. A hamiltonian path from y
// whose last vertex w has an edge outside the path to an earlier vertex x != y gives a spanning
// lollipop with branch vertex x; every lollipop arises twice, once for each direction of its cycle.
// S_y is found from its definition, by listing the hamiltonian cycles of GP(n,2) - y, and null
// pairs are counted by their definition: x is not on S_y and the three numbers l_e(y,x) are even.
// Integers only. The last line is PASS (exit status 0) or FAIL (exit status 1).
package main

import (
	"fmt"
	"os"
	"slices"
	"strconv"
	"strings"
)

// adj[v] lists the three neighbours of v; the vertex u_i is 2i and v_i is 2i+1.
var adj [][]int

func build(n int) {
	adj = make([][]int, 2*n)
	add := func(a, b int) { adj[a] = append(adj[a], b); adj[b] = append(adj[b], a) }
	for i := 0; i < n; i++ {
		add(2*i, 2*((i+1)%n))
		add(2*i, 2*i+1)
		add(2*i+1, 2*((i+2)%n)+1)
	}
	for _, a := range adj {
		slices.Sort(a)
	}
}

func label(v int) string { return string("uv"[v%2]) + strconv.Itoa(v/2) }

// listPaths calls found for every path that starts at start and visits every vertex but deleted
// (every vertex if deleted is -1). Depth first search.
func listPaths(start, deleted int, found func(path []int)) {
	used := make([]bool, len(adj))
	need := len(adj)
	if deleted >= 0 {
		used[deleted] = true
		need--
	}
	used[start] = true
	path := []int{start}
	var extend func()
	extend = func() {
		if len(path) == need {
			found(path)
			return
		}
		head := path[len(path)-1]
		// An unvisited vertex with no neighbour that is unvisited or the head cannot be visited;
		// one with a single such neighbour must be the last vertex, so there is at most one.
		ends := 0
		for v := range adj {
			if used[v] {
				continue
			}
			open := 0
			for _, w := range adj[v] {
				if !used[w] || w == head {
					open++
				}
			}
			if open == 1 {
				ends++
			}
			if open == 0 || ends > 1 {
				return
			}
		}
		for _, w := range adj[head] {
			if !used[w] {
				used[w] = true
				path = append(path, w)
				extend()
				path = path[:len(path)-1]
				used[w] = false
			}
		}
	}
	extend()
}

// half returns k/2; every object counted here is found once in each of two directions.
func half(k int) int {
	if k%2 != 0 {
		panic("an object was found in one direction only")
	}
	return k / 2
}

// numbers returns pi[x][j] and lollipops[x][j], where the edge e joins x to adj[x][j].
func numbers(y int) (pi, lollipops [][3]int) {
	pi = make([][3]int, len(adj))
	lollipops = make([][3]int, len(adj))
	pos := make([]int, len(adj))
	listPaths(y, -1, func(p []int) {
		for i, v := range p {
			pos[v] = i
		}
		last := p[len(p)-1]
		pi[last][slices.Index(adj[last], p[len(p)-2])]++
		for _, x := range adj[last] {
			if pos[x] > 0 && pos[x] < len(p)-2 {
				lollipops[x][slices.Index(adj[x], p[pos[x]-1])]++
			}
		}
	})
	for x := range lollipops {
		for j := range lollipops[x] {
			lollipops[x][j] = half(lollipops[x][j])
		}
	}
	return pi, lollipops
}

// deletedCycles returns the number of hamiltonian cycles of GP(n,2) - y and the edges of S_y, which
// are the edges on an odd number of these cycles, as pairs with the smaller vertex first.
func deletedCycles(y int) (cycles int, sum [][2]int) {
	through := map[[2]int]int{}
	listPaths(adj[y][0], y, func(p []int) {
		if !slices.Contains(adj[p[0]], p[len(p)-1]) {
			return
		}
		cycles++
		for i, v := range p {
			w := p[(i+1)%len(p)]
			through[[2]int{min(v, w), max(v, w)}]++
		}
	})
	for a := range adj {
		for _, b := range adj[a] {
			if a < b && half(through[[2]int{a, b}])%2 == 1 {
				sum = append(sum, [2]int{a, b})
			}
		}
	}
	return half(cycles), sum
}

// missed returns the vertices other than y that are on none of the given edges.
func missed(y int, edges [][2]int) (out []int) {
	for x := range adj {
		on := func(e [2]int) bool { return e[0] == x || e[1] == x }
		if x != y && !slices.ContainsFunc(edges, on) {
			out = append(out, x)
		}
	}
	return out
}

func checkGP(n int) bool {
	build(n)
	pass := true
	for y := 0; y < 2; y++ {
		pi, lollipops := numbers(y)
		_, sum := deletedCycles(y)
		off := missed(y, sum)
		null, bad := 0, 0
		for x := range adj {
			if x == y {
				continue
			}
			p, l := pi[x], lollipops[x]
			if slices.Contains(off, x) && l[0]%2 == 0 && l[1]%2 == 0 && l[2]%2 == 0 {
				null++
			}
			if p[0]+p[1]+p[2] == 0 {
				bad++
			}
			a, b, c := label(adj[x][0]), label(adj[x][1]), label(adj[x][2])
			fmt.Printf("six n=%d y=%s x=%s pi %s:%d %s:%d %s:%d l %s:%d %s:%d %s:%d\n", n, label(y), label(x),
				a, p[0], b, p[1], c, p[2], a, l[0], b, l[1], c, l[2])
		}
		fmt.Printf("GP(%d,2) y=%s: %d vertices x, null pairs %d, bad pairs %d; %d vertices x not on S_y\n",
			n, label(y), len(adj)-1, null, bad, len(off))
		pass = pass && null == 0 && bad == 0
	}
	return pass
}

// isCycle tells whether the given edges form one cycle.
func isCycle(edges [][2]int) bool {
	next := map[int][]int{}
	for _, e := range edges {
		next[e[0]] = append(next[e[0]], e[1])
		next[e[1]] = append(next[e[1]], e[0])
	}
	for _, w := range next {
		if len(w) != 2 {
			return false
		}
	}
	steps, prev, v := 0, -1, edges[0][0]
	for steps == 0 || v != edges[0][0] {
		w := next[v][0]
		if w == prev {
			w = next[v][1]
		}
		prev, v = v, w
		steps++
	}
	return steps == len(edges)
}

// thick lists the thick edges of Figure 2.
const thick = "u1u2 u1v1 u2v2 u3u4 u3v3 u4u5 u5u6 u6v6 u7u8 u7v7 u8v8 v0v2 v0v7 v1v3 v6v8"

func example(y int) bool {
	build(9)
	const x = 2*4 + 1 // v_4
	cycles, sum := deletedCycles(y)
	names := []string{}
	for _, e := range sum {
		a, b := label(e[0]), label(e[1])
		names = append(names, min(a, b)+max(a, b))
	}
	slices.Sort(names)
	line := strings.Join(names, " ")
	off := missed(y, sum)
	offNames := []string{}
	for _, v := range off {
		offNames = append(offNames, label(v))
	}
	_, lollipops := numbers(y)
	l := lollipops[x]
	fmt.Printf("C = GP(9,2), y = %s: C - y has %d hamiltonian cycles\n", label(y), cycles)
	fmt.Printf("S_y has %d edges, one cycle: %v\n", len(sum), isCycle(sum))
	fmt.Printf("S_y: %s\n", line)
	fmt.Printf("S_y is the set of thick edges of Figure 2: %v\n", line == thick)
	fmt.Printf("vertices other than y that S_y misses: %v\n", offNames)
	fmt.Printf("l_e(y,v4): e=v4%s: %d, e=v4%s: %d, e=v4%s: %d\n",
		label(adj[x][0]), l[0], label(adj[x][1]), l[1], label(adj[x][2]), l[2])
	return cycles == 3 && isCycle(sum) && line == thick && slices.Equal(offNames, []string{"v4", "v5"}) &&
		l == [3]int{1, 3, 3} // the neighbours of v_4 in the order v_2, u_4, v_6
}

func main() {
	pass := len(os.Args) > 1
	if len(os.Args) == 3 && os.Args[1] == "example" {
		pass = example(slices.Index([]string{"u0", "v0"}, os.Args[2]))
	} else {
		for _, a := range os.Args[1:] {
			n, err := strconv.Atoi(a)
			if err != nil {
				panic(err)
			}
			pass = checkGP(n) && pass
		}
	}
	if !pass {
		fmt.Println("FAIL")
		os.Exit(1)
	}
	fmt.Println("PASS")
}
