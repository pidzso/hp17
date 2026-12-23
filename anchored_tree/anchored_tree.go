// anchored_tree: anchored case tree for (n, a, d) universal partial cycles (Section 5 of the paper).
// Standard library only; build with "go build" in this folder. The anchor window (covering the constant word)
// sits at positions 0..n-1 of an integer line, all its letters are label 0.
// The frame is a d-subset F of Z_n: position p is a wildcard iff p mod n is in F.
// Positions are filled alternately right, left, right, ... (order independent of letters).
// A new letter is an existing label or the next new label (first-occurrence naming).
// Test C: two complete windows that agree on every offset where both have a letter share a word.
// Test W: a word w over the allowed labels, covered by no complete window, such that for every
// class r (window pattern) some complete window agrees with w on the offsets that are letters
// in both patterns, can be covered by no window: dead.
// Allowed labels in w: the labels present in the branch (default), or 0..A-1 with -A (fixed alphabet).
package main

import (
	"bufio"
	"flag"
	"fmt"
	"os"
	"time"
)

var n, d, A, maxSpan int
var useW bool
var frame []bool
var pat [][]bool // pat[r][j]: offset j is a letter in a window whose start is r mod n
var deadline time.Time
var timedOut bool
var tick int

const OFF = 512

var arr [2 * OFF]int8

type win struct {
	start int
	r     int
	let   []int8
}

var wins []win

// stats per frame
var nodes, leavesC, leavesW, survivors int64
var maxSpanClosed, maxLabelsClosed, maxLeft, maxRight int

func mod(a, m int) int { return ((a % m) + m) % m }

func checkClock() {
	tick++
	if tick&0x3ff == 0 {
		if time.Now().After(deadline) {
			timedOut = true
		}
	}
}

func share(x, y *win) bool {
	for j := 0; j < n; j++ {
		if x.let[j] >= 0 && y.let[j] >= 0 && x.let[j] != y.let[j] {
			return false
		}
	}
	return true
}

// dead-word search
var wbuf []int8

func deadRec(j int, Kw int, alive [][]bool, cov []bool) bool {
	checkClock()
	if timedOut {
		return false
	}
	nw := len(wins)
	if j == n {
		for x := 0; x < nw; x++ {
			if cov[x] {
				return false
			}
		}
		return true // every class has an alive blocker (pruned otherwise)
	}
	na := make([][]bool, n)
	nc := make([]bool, nw)
	for c := int8(0); int(c) < Kw; c++ {
		ok := true
		for x := 0; x < nw; x++ {
			nc[x] = cov[x] && (wins[x].let[j] < 0 || wins[x].let[j] == c)
		}
		for r := 0; r < n && ok; r++ {
			row := make([]bool, nw)
			any := false
			for x := 0; x < nw; x++ {
				v := alive[r][x]
				if v && pat[r][j] && wins[x].let[j] >= 0 && wins[x].let[j] != c {
					v = false
				}
				row[x] = v
				if v {
					any = true
				}
			}
			na[r] = row
			if !any {
				ok = false
			}
		}
		if !ok {
			continue
		}
		wbuf[j] = c
		nc2 := make([]bool, nw)
		copy(nc2, nc)
		na2 := make([][]bool, n)
		copy(na2, na)
		if deadRec(j+1, Kw, na2, nc2) {
			return true
		}
	}
	return false
}

func deadWord(K int) bool {
	Kw := K
	if A > 0 {
		Kw = A
	}
	nw := len(wins)
	alive := make([][]bool, n)
	for r := 0; r < n; r++ {
		alive[r] = make([]bool, nw)
		for x := range alive[r] {
			alive[r][x] = true
		}
	}
	cov := make([]bool, nw)
	for x := range cov {
		cov[x] = true
	}
	return deadRec(0, Kw, alive, cov)
}

func mkwin(start int) win {
	w := win{start: start, r: mod(start, n), let: make([]int8, n)}
	for j := 0; j < n; j++ {
		w.let[j] = arr[start+j+OFF]
	}
	return w
}

// certificate output: one line per leaf.
//   FRAME LO STRING C i j        windows starting at i and j share a word
//   FRAME LO STRING W w b0..b(n-1)  w is dead; b_r = start of a complete window blocking class r
var certOut *bufio.Writer
var curFrame string

func stateString(lo, hi int) string {
	b := make([]byte, hi-lo+1)
	for p := lo; p <= hi; p++ {
		if arr[p+OFF] < 0 {
			b[p-lo] = '*'
		} else {
			b[p-lo] = byte('0' + arr[p+OFF])
		}
	}
	return string(b)
}

func certC(lo, hi, i, j int) {
	if certOut != nil {
		fmt.Fprintf(certOut, "%s %d %s C %d %d\n", curFrame, lo, stateString(lo, hi), i, j)
	}
}

func certW(lo, hi int) {
	if certOut == nil {
		return
	}
	wb := make([]byte, n)
	for j := 0; j < n; j++ {
		wb[j] = byte('0' + wbuf[j])
	}
	fmt.Fprintf(certOut, "%s %d %s W %s", curFrame, lo, stateString(lo, hi), string(wb))
	for r := 0; r < n; r++ {
		found := false
		for x := range wins {
			ok := true
			for j := 0; j < n; j++ {
				if pat[r][j] && wins[x].let[j] >= 0 && wins[x].let[j] != wbuf[j] {
					ok = false
					break
				}
			}
			if ok {
				fmt.Fprintf(certOut, " %d", wins[x].start)
				found = true
				break
			}
		}
		if !found {
			panic("no blocker for a dead word")
		}
	}
	fmt.Fprintln(certOut)
}

func closeLeaf(lo, hi, K int, byW bool) {
	if byW {
		leavesW++
	} else {
		leavesC++
	}
	if hi-lo+1 > maxSpanClosed {
		maxSpanClosed = hi - lo + 1
	}
	if K > maxLabelsClosed {
		maxLabelsClosed = K
	}
	if -lo > maxLeft {
		maxLeft = -lo
	}
	if hi-(n-1) > maxRight {
		maxRight = hi - (n - 1)
	}
}

// rec: interval [lo,hi] is filled, all windows inside are in wins and passed the tests.
func rec(lo, hi, K, step int) {
	checkClock()
	if timedOut {
		return
	}
	if hi-lo+1 >= maxSpan {
		survivors++
		return
	}
	var p, ws int
	nlo, nhi := lo, hi
	if step%2 == 0 {
		p = hi + 1
		ws = p - n + 1
		nhi = p
	} else {
		p = lo - 1
		ws = p
		nlo = p
	}
	try := func(c int8, K2 int) {
		nodes++
		arr[p+OFF] = c
		w := mkwin(ws)
		for x := range wins {
			if share(&wins[x], &w) {
				certC(nlo, nhi, wins[x].start, w.start)
				closeLeaf(nlo, nhi, K2, false)
				return
			}
		}
		wins = append(wins, w)
		if useW && deadWord(K2) {
			certW(nlo, nhi)
			closeLeaf(nlo, nhi, K2, true)
		} else if !timedOut {
			rec(nlo, nhi, K2, step+1)
		}
		wins = wins[:len(wins)-1]
	}
	if frame[mod(p, n)] {
		try(-1, K)
		return
	}
	top := K // labels 0..K-1 existing, K = new
	if A > 0 && top > A-1 {
		top = A - 1
	}
	for c := 0; c <= top; c++ {
		K2 := K
		if c == K {
			K2 = K + 1
		}
		try(int8(c), K2)
		if timedOut {
			return
		}
	}
}

func curtained(f []bool) bool { // f[j] true = wildcard, window frame of the anchor
	for k := 1; k <= n; k++ {
		ok := true
		for i := 0; i < k; i++ {
			if !(f[i] || f[n-k+i]) {
				ok = false
				break
			}
		}
		if ok {
			return true
		}
	}
	return false
}

// doReplay: soundness control. Takes a real upcycle, and for every letter c anchors at the
// window covering c^n, relabels by first occurrence along the fill order, and runs tests C and W
// at every step up to span min(L, maxSpan). No test may fire.
func doReplay(file string) {
	raw, err := os.ReadFile(file)
	if err != nil {
		fmt.Printf("anchored_tree: FAIL (%v)\n", err)
		os.Exit(1)
	}
	var u []int
	amax := 0
	for _, ch := range raw {
		if ch == '*' {
			u = append(u, -1)
		} else if ch >= '0' && ch <= '9' {
			u = append(u, int(ch-'0'))
			if int(ch-'0')+1 > amax {
				amax = int(ch-'0') + 1
			}
		}
	}
	L := len(u)
	wbuf = make([]int8, n)
	frame = make([]bool, n)
	pat = make([][]bool, n)
	for r := range pat {
		pat[r] = make([]bool, n)
	}
	cap := maxSpan
	if cap > L {
		cap = L
	}
	fired := 0
	for c := 0; c < amax; c++ {
		s := -1
		for i := 0; i < L; i++ {
			ok := true
			for j := 0; j < n; j++ {
				x := u[(i+j)%L]
				if x >= 0 && x != c {
					ok = false
					break
				}
			}
			if ok {
				if s >= 0 {
					fmt.Println("anchored_tree: FAIL (two windows cover a constant word: not an upcycle)")
					os.Exit(1)
				}
				s = i
			}
		}
		if s < 0 {
			fmt.Println("anchored_tree: FAIL (no window covers a constant word: not an upcycle)")
			os.Exit(1)
		}
		for r := 0; r < n; r++ {
			frame[r] = u[(s+r)%L] < 0
		}
		for r := 0; r < n; r++ {
			for j := 0; j < n; j++ {
				pat[r][j] = !frame[mod(r+j, n)]
			}
		}
		lab := map[int]int8{c: 0}
		K := 1
		get := func(p int) int8 { // position p on the line = cycle position s+p
			x := u[mod(s+p, L)]
			if (x < 0) != frame[mod(p, n)] {
				fmt.Println("anchored_tree: FAIL (frame not n-periodic on the explored span)")
				os.Exit(1)
			}
			if x < 0 {
				return -1
			}
			l, ok := lab[x]
			if !ok {
				l = int8(K)
				lab[x] = l
				K++
			}
			return l
		}
		for p := 0; p < n; p++ {
			arr[p+OFF] = get(p)
		}
		wins = wins[:0]
		wins = append(wins, mkwin(0))
		lo, hi := 0, n-1
		for step := 0; hi-lo+1 < cap; step++ {
			var p, ws int
			if step%2 == 0 {
				p = hi + 1
				ws = p - n + 1
				hi = p
			} else {
				p = lo - 1
				ws = p
				lo = p
			}
			arr[p+OFF] = get(p)
			w := mkwin(ws)
			for x := range wins {
				if share(&wins[x], &w) {
					fmt.Printf("C FIRED on a real upcycle: anchor letter %d span %d\n", c, hi-lo+1)
					fired++
				}
			}
			wins = append(wins, w)
			if useW && deadWord(K) {
				fmt.Printf("W FIRED on a real upcycle: anchor letter %d span %d\n", c, hi-lo+1)
				fired++
			}
			if timedOut {
				fmt.Println("anchored_tree: FAIL (timeout)")
				os.Exit(1)
			}
		}
		fmt.Printf("replay anchor letter %d: start %d, span reached %d, labels %d\n", c, s, hi-lo+1, K)
	}
	fmt.Printf("replay %s: L=%d alphabet=%d A=%d tests fired=%d\n", file, L, amax, A, fired)
	if fired > 0 {
		fmt.Printf("anchored_tree: FAIL (replay of %s: a test fired %d times on a real upcycle)\n", file, fired)
		os.Exit(1)
	}
	fmt.Printf("anchored_tree: PASS (replay of %s with n=%d: no test fired up to span %d from each of the %d constant words)\n", file, n, cap, amax)
}

func main() {
	flag.IntVar(&n, "n", 7, "window length")
	flag.IntVar(&d, "d", 3, "wildcards per window")
	flag.IntVar(&A, "A", 0, "fixed alphabet size (0 = alphabet-free, W over present labels)")
	flag.IntVar(&maxSpan, "span", 0, "span cap (default 4n)")
	noW := flag.Bool("noW", false, "test C only")
	secs := flag.Int("secs", 600, "time cap in seconds")
	verbose := flag.Bool("v", false, "print every frame")
	replay := flag.String("replay", "", "file with a real upcycle: feed it through the tests (soundness control)")
	cert := flag.String("cert", "", "write one certificate line per leaf to this file")
	flag.Parse()
	useW = !*noW
	if maxSpan == 0 {
		maxSpan = 4 * n
	}
	if *replay != "" {
		deadline = time.Now().Add(time.Duration(*secs) * time.Second)
		doReplay(*replay)
		return
	}
	deadline = time.Now().Add(time.Duration(*secs) * time.Second)
	t0 := time.Now()
	if *cert != "" {
		cf, err := os.Create(*cert)
		if err != nil {
			fmt.Printf("anchored_tree: FAIL (%v)\n", err)
			os.Exit(1)
		}
		certOut = bufio.NewWriter(cf)
		defer cf.Close()
		defer certOut.Flush()
	}
	wbuf = make([]int8, n)
	frame = make([]bool, n)
	pat = make([][]bool, n)
	for r := range pat {
		pat[r] = make([]bool, n)
	}
	var totNodes, totC, totW int64
	frames, closed, open, curt, curtClosed, uncurtClosed := 0, 0, 0, 0, 0, 0
	gSpan, gLab, gL, gR := 0, 0, 0, 0
	var openList []string
	for mask := 0; mask < 1<<uint(n); mask++ {
		cnt := 0
		for j := 0; j < n; j++ {
			if mask>>uint(j)&1 == 1 {
				cnt++
			}
		}
		if cnt != d {
			continue
		}
		for j := 0; j < n; j++ {
			frame[j] = mask>>uint(j)&1 == 1
		}
		for r := 0; r < n; r++ {
			for j := 0; j < n; j++ {
				pat[r][j] = !frame[mod(r+j, n)]
			}
		}
		frames++
		{
			fb := make([]byte, n)
			for j := 0; j < n; j++ {
				if frame[j] {
					fb[j] = '*'
				} else {
					fb[j] = '.'
				}
			}
			curFrame = string(fb)
		}
		nodes, leavesC, leavesW, survivors = 0, 0, 0, 0
		maxSpanClosed, maxLabelsClosed, maxLeft, maxRight = 0, 0, 0, 0
		for p := 0; p < n; p++ {
			if frame[p] {
				arr[p+OFF] = -1
			} else {
				arr[p+OFF] = 0
			}
		}
		wins = wins[:0]
		wins = append(wins, mkwin(0))
		rec(0, n-1, 1, 0)
		if timedOut {
			fmt.Printf("anchored_tree: FAIL (timeout at frame mask %d after %.1fs)\n", mask, time.Since(t0).Seconds())
			os.Exit(1)
		}
		fs := ""
		for j := 0; j < n; j++ {
			if frame[j] {
				fs += "*"
			} else {
				fs += "."
			}
		}
		cu := curtained(frame)
		if cu {
			curt++
		}
		if survivors == 0 {
			closed++
			if cu {
				curtClosed++
			} else {
				uncurtClosed++
			}
		} else {
			open++
			openList = append(openList, fs)
		}
		if *verbose {
			fmt.Printf("frame %s curtained=%v closed=%v nodes=%d leavesC=%d leavesW=%d survivors=%d span=%d labels=%d left=%d right=%d\n",
				fs, cu, survivors == 0, nodes, leavesC, leavesW, survivors, maxSpanClosed, maxLabelsClosed, maxLeft, maxRight)
		}
		totNodes += nodes
		totC += leavesC
		totW += leavesW
		if maxSpanClosed > gSpan {
			gSpan = maxSpanClosed
		}
		if maxLabelsClosed > gLab {
			gLab = maxLabelsClosed
		}
		if maxLeft > gL {
			gL = maxLeft
		}
		if maxRight > gR {
			gR = maxRight
		}
	}
	fmt.Printf("n=%d d=%d A=%d W=%v spancap=%d: frames=%d closed=%d open=%d | curtained=%d (closed %d) uncurtained closed=%d | nodes=%d leavesC=%d leavesW=%d | max span at closure=%d (left %d, right %d) max labels=%d | %.1fs\n",
		n, d, A, useW, maxSpan, frames, closed, open, curt, curtClosed, uncurtClosed, totNodes, totC, totW, gSpan, gL, gR, gLab, time.Since(t0).Seconds())
	if len(openList) > 0 {
		fmt.Printf("open frames: %v\n", openList)
	}
	if !useW {
		if curtClosed == curt && uncurtClosed == 0 {
			fmt.Printf("anchored_tree: PASS (n=%d d=%d, test C only, span cap %d: C closes exactly the %d curtained frames; %d uncurtained frames stay open)\n", n, d, maxSpan, curt, open)
			return
		}
		fmt.Printf("anchored_tree: FAIL (n=%d d=%d, test C only: closed %d of %d curtained and %d uncurtained frames)\n", n, d, curtClosed, curt, uncurtClosed)
		os.Exit(1)
	}
	if open > 0 {
		fmt.Printf("anchored_tree: FAIL (n=%d d=%d: %d of %d frames not closed within span %d)\n", n, d, open, frames, maxSpan)
		os.Exit(1)
	}
	where := ""
	if *cert != "" {
		where = ", certificate written to " + *cert
	}
	fmt.Printf("anchored_tree: PASS (n=%d d=%d: all %d frames closed by %d leaves, span %d, %d uncurtained frames%s)\n", n, d, frames, totC+totW, gSpan, frames-curt, where)
}
