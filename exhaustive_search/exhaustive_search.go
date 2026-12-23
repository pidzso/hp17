// exhaustive_search: exhaustive search for (n, a, d) upcycles straight from the definition.
// Standard library only; build with "go build" in this folder.
// The cycle has length L = a^(n-d). The wildcard set is invariant under the shift by n, hence
// under g = gcd(n, L); every subset G of Z_g with |G| * n / g = d is tried as the frame
// (no symmetry reduction except, with -fix0, the first letter position holds letter 0, which is
// sound by renaming letters). Letters are filled in cyclic order; when a window is complete its
// a^d words must all be uncovered, then they are marked. A full assignment in which all L windows
// are accepted covers L * a^d = a^n distinct words, i.e. is an upcycle.
// -accept FILE feeds a given word through the same window test (positive control).
package main

import (
	"flag"
	"fmt"
	"os"
	"time"
)

var n, a, d, L, g int
var u []int8
var isStar []bool
var covered []bool
var pw []int // pw[j] = a^(n-1-j)
var nodes, sols int64
var deadline time.Time
var timedOut bool
var tick int
var stopFirst bool
var firstSol string

func gcd(x, y int) int {
	for y != 0 {
		x, y = y, x%y
	}
	return x
}

// tryWindow: window starting at cycle position s (all its positions filled).
// Returns false if one of its words is already covered; otherwise marks them and returns true.
var fillBuf []int

func words(s int) []int {
	base := 0
	var free []int
	for j := 0; j < n; j++ {
		x := u[(s+j)%L]
		if x < 0 {
			free = append(free, pw[j])
		} else {
			base += int(x) * pw[j]
		}
	}
	res := []int{base}
	for _, w := range free {
		m := len(res)
		for c := 1; c < a; c++ {
			for i := 0; i < m; i++ {
				res = append(res, res[i]+c*w)
			}
		}
	}
	return res
}

func tryWindow(s int) ([]int, bool) {
	ws := words(s)
	for _, w := range ws {
		if covered[w] {
			return nil, false
		}
	}
	for _, w := range ws {
		covered[w] = true
	}
	return ws, true
}

func unmark(ws []int) {
	for _, w := range ws {
		covered[w] = false
	}
}

func rec(i int, fix0 bool) {
	tick++
	if tick&0xfff == 0 && time.Now().After(deadline) {
		timedOut = true
	}
	if timedOut || (stopFirst && sols > 0) {
		return
	}
	if i == L {
		// wrap windows: starts L-n+1 .. L-1
		var marked [][]int
		ok := true
		for s := L - n + 1; s < L; s++ {
			ws, good := tryWindow(s)
			if !good {
				ok = false
				break
			}
			marked = append(marked, ws)
		}
		if ok {
			sols++
			if firstSol == "" {
				b := make([]byte, L)
				for k := 0; k < L; k++ {
					if u[k] < 0 {
						b[k] = '*'
					} else {
						b[k] = byte('0' + u[k])
					}
				}
				firstSol = string(b)
			}
		}
		for _, ws := range marked {
			unmark(ws)
		}
		return
	}
	lo, hi := 0, a-1
	if isStar[i] {
		lo, hi = -1, -1
	} else if fix0 && firstLetter == i {
		hi = 0
	}
	for c := lo; c <= hi; c++ {
		nodes++
		u[i] = int8(c)
		if i >= n-1 {
			ws, good := tryWindow(i - n + 1)
			if good {
				rec(i+1, fix0)
				unmark(ws)
			}
		} else {
			rec(i+1, fix0)
		}
		if timedOut {
			return
		}
	}
}

var firstLetter int

func main() {
	flag.IntVar(&n, "n", 8, "")
	flag.IntVar(&a, "a", 2, "")
	flag.IntVar(&d, "d", 2, "")
	fix0 := flag.Bool("fix0", false, "first letter position holds letter 0 (renaming)")
	secs := flag.Int("secs", 600, "time cap")
	first := flag.Bool("first", false, "stop each frame at the first solution")
	accept := flag.String("accept", "", "word file to feed through the window test")
	only := flag.Int("frame", -1, "only this frame mask")
	flag.Parse()
	stopFirst = *first
	deadline = time.Now().Add(time.Duration(*secs) * time.Second)
	t0 := time.Now()
	L = 1
	for i := 0; i < n-d; i++ {
		L *= a
	}
	g = gcd(n, L)
	tot := 1
	for i := 0; i < n; i++ {
		tot *= a
	}
	pw = make([]int, n)
	pw[n-1] = 1
	for j := n - 2; j >= 0; j-- {
		pw[j] = pw[j+1] * a
	}
	covered = make([]bool, tot)
	u = make([]int8, L)
	isStar = make([]bool, L)
	if *accept != "" {
		raw, err := os.ReadFile(*accept)
		if err != nil {
			fmt.Printf("exhaustive_search: FAIL (%v)\n", err)
			os.Exit(1)
		}
		k := 0
		for _, ch := range raw {
			if ch == '*' {
				u[k] = -1
				k++
			} else if ch >= '0' && ch <= '9' {
				u[k] = int8(ch - '0')
				k++
			}
			if k == L {
				break
			}
		}
		if k != L {
			fmt.Println("accept: wrong length", k, L)
			fmt.Println("exhaustive_search: FAIL (word has the wrong length)")
			os.Exit(1)
		}
		okAll := true
		for s := 0; s < L; s++ {
			if _, good := tryWindow(s); !good {
				okAll = false
				fmt.Println("accept: window", s, "rejected")
				break
			}
		}
		cnt := 0
		for _, c := range covered {
			if c {
				cnt++
			}
		}
		fmt.Printf("accept %s: all windows accepted=%v covered=%d of %d\n", *accept, okAll, cnt, tot)
		if okAll && cnt == tot {
			fmt.Printf("exhaustive_search: PASS (%s passes the window test: all %d windows accepted, %d words covered)\n", *accept, L, tot)
			return
		}
		fmt.Printf("exhaustive_search: FAIL (%s is rejected by the window test)\n", *accept)
		os.Exit(1)
	}
	var totalSols, totalNodes int64
	frames := 0
	for mask := 0; mask < 1<<uint(g); mask++ {
		cnt := 0
		for j := 0; j < g; j++ {
			if mask>>uint(j)&1 == 1 {
				cnt++
			}
		}
		if cnt*n != d*g {
			continue
		}
		if *only >= 0 && mask != *only {
			continue
		}
		frames++
		firstLetter = -1
		for p := 0; p < L; p++ {
			isStar[p] = mask>>uint(p%g)&1 == 1
			if !isStar[p] && firstLetter < 0 {
				firstLetter = p
			}
		}
		nodes, sols = 0, 0
		firstSol = ""
		rec(0, *fix0)
		if timedOut {
			fmt.Printf("exhaustive_search: FAIL (timeout in frame mask %d after %.1fs, nodes so far %d)\n", mask, time.Since(t0).Seconds(), nodes)
			os.Exit(1)
		}
		fs := ""
		for j := 0; j < g; j++ {
			if mask>>uint(j)&1 == 1 {
				fs += "*"
			} else {
				fs += "."
			}
		}
		fmt.Printf("frame %s: solutions=%d nodes=%d\n", fs, sols, nodes)
		if firstSol != "" {
			fmt.Printf("  first: %s\n", firstSol)
		}
		totalSols += sols
		totalNodes += nodes
	}
	fmt.Printf("n=%d a=%d d=%d L=%d g=%d fix0=%v first=%v: frames=%d solutions=%d nodes=%d %.1fs\n",
		n, a, d, L, g, *fix0, stopFirst, frames, totalSols, totalNodes, time.Since(t0).Seconds())
	fmt.Printf("exhaustive_search: PASS (n=%d a=%d d=%d: search complete over %d frames, %d upcycles found)\n", n, a, d, frames, totalSols)
}
