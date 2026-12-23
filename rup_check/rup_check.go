// rup_check: forward RUP checker for a DRUP proof. Standard library only; build with "go build" in this folder.
// usage: rup_check CNF PROOF [secs]
// Every lemma of the proof must follow by unit propagation from the clauses of the CNF and the
// earlier lemmas (reverse unit propagation). Deletion lines ("d ...") are ignored: keeping a clause
// that the solver deleted only adds clauses that are already implied, so the check stays sound.
// The verdict VERIFIED UNSAT is given only when unit propagation at the root reaches a conflict.
package main

import (
	"bufio"
	"fmt"
	"os"
	"strconv"
	"strings"
	"time"
)

var clauses [][]int32 // literals encoded: 2*(v-1) + (1 if negative)
var watches [][]int32 // per literal: clause indices watching it
var val []int8        // per variable: 0 unassigned, 1 true, -1 false
var trail []int32
var qhead int
var rootConflict bool
var nvars int

func enc(x int) int32 {
	if x > 0 {
		return int32(2 * (x - 1))
	}
	return int32(2*(-x-1) + 1)
}
func neg(l int32) int32 { return l ^ 1 }
func value(l int32) int8 {
	v := val[l>>1]
	if l&1 == 1 {
		return -v
	}
	return v
}
func assign(l int32) {
	if l&1 == 1 {
		val[l>>1] = -1
	} else {
		val[l>>1] = 1
	}
	trail = append(trail, l)
}
func grow(v int) {
	for nvars < v {
		nvars++
		val = append(val, 0)
		watches = append(watches, nil, nil)
	}
}

// propagate returns true on conflict.
func propagate() bool {
	for qhead < len(trail) {
		p := trail[qhead]
		qhead++
		fl := neg(p)
		ws := watches[fl]
		keep := ws[:0]
		conflict := false
		for i := 0; i < len(ws); i++ {
			ci := ws[i]
			c := clauses[ci]
			if conflict {
				keep = append(keep, ci)
				continue
			}
			if c[0] == fl {
				c[0], c[1] = c[1], c[0]
			}
			if value(c[0]) == 1 {
				keep = append(keep, ci)
				continue
			}
			found := false
			for k := 2; k < len(c); k++ {
				if value(c[k]) != -1 {
					c[1], c[k] = c[k], c[1]
					watches[c[1]] = append(watches[c[1]], ci)
					found = true
					break
				}
			}
			if found {
				continue
			}
			keep = append(keep, ci)
			if value(c[0]) == -1 {
				conflict = true
			} else {
				assign(c[0])
			}
		}
		watches[fl] = keep
		if conflict {
			return true
		}
	}
	return false
}

func backtrack(to int) {
	for len(trail) > to {
		l := trail[len(trail)-1]
		val[l>>1] = 0
		trail = trail[:len(trail)-1]
	}
	qhead = to
}

// addClause at root level (all assignments on the trail are root assignments, fully propagated).
func addClause(lits []int32) {
	if rootConflict {
		return
	}
	// remove duplicates, detect tautology
	seen := map[int32]bool{}
	var c []int32
	for _, l := range lits {
		if seen[neg(l)] {
			return // tautology
		}
		if !seen[l] {
			seen[l] = true
			c = append(c, l)
		}
	}
	// order: non-false literals first
	nf := 0
	for i := range c {
		if value(c[i]) != -1 {
			c[nf], c[i] = c[i], c[nf]
			nf++
		}
	}
	if nf == 0 {
		rootConflict = true
		return
	}
	if len(c) >= 2 {
		ci := int32(len(clauses))
		clauses = append(clauses, c)
		watches[c[0]] = append(watches[c[0]], ci)
		watches[c[1]] = append(watches[c[1]], ci)
	}
	if nf == 1 && value(c[0]) == 0 {
		assign(c[0])
		if propagate() {
			rootConflict = true
		}
	}
}

// rup: is the clause implied by unit propagation?
func rup(lits []int32) bool {
	if rootConflict {
		return true
	}
	root := len(trail)
	ok := false
	for _, l := range lits {
		v := value(l)
		if v == 1 {
			ok = true // satisfied at the root, or tautology
			break
		}
		if v == 0 {
			assign(neg(l))
		}
	}
	if !ok {
		ok = propagate()
	}
	backtrack(root)
	return ok
}

func parseLine(line string) ([]int32, bool) {
	f := strings.Fields(line)
	var lits []int32
	for _, t := range f {
		x, err := strconv.Atoi(t)
		if err != nil {
			return nil, false
		}
		if x == 0 {
			return lits, true
		}
		if x < 0 {
			grow(-x)
		} else {
			grow(x)
		}
		lits = append(lits, enc(x))
	}
	return lits, false
}

func main() {
	if len(os.Args) < 3 {
		fmt.Println("usage: rup_check CNF PROOF [secs]")
		fmt.Println("rup_check: FAIL (missing arguments)")
		os.Exit(1)
	}
	secs := 600
	if len(os.Args) > 3 {
		secs, _ = strconv.Atoi(os.Args[3])
	}
	t0 := time.Now()
	deadline := t0.Add(time.Duration(secs) * time.Second)
	fh, err := os.Open(os.Args[1])
	if err != nil {
		fmt.Printf("rup_check: FAIL (%v)\n", err)
		os.Exit(1)
	}
	sc := bufio.NewScanner(fh)
	sc.Buffer(make([]byte, 1<<20), 1<<26)
	nOrig := 0
	for sc.Scan() {
		line := sc.Text()
		if line == "" || line[0] == 'c' || line[0] == 'p' {
			continue
		}
		lits, ok := parseLine(line)
		if !ok {
			fmt.Println("bad CNF line:", line)
			fmt.Println("rup_check: FAIL (bad CNF line)")
			os.Exit(1)
		}
		addClause(lits)
		nOrig++
	}
	fh.Close()
	fmt.Printf("CNF: vars=%d clauses=%d root conflict after loading=%v\n", nvars, nOrig, rootConflict)
	ph, err := os.Open(os.Args[2])
	if err != nil {
		fmt.Printf("rup_check: FAIL (%v)\n", err)
		os.Exit(1)
	}
	sc = bufio.NewScanner(ph)
	sc.Buffer(make([]byte, 1<<20), 1<<26)
	lemmas, dels, lineNo := 0, 0, 0
	sawEmpty := false
	for sc.Scan() {
		lineNo++
		if lineNo&0xff == 0 && time.Now().After(deadline) {
			fmt.Println("rup_check: FAIL (timeout)")
			os.Exit(1)
		}
		line := strings.TrimSpace(sc.Text())
		if line == "" || line[0] == 'c' {
			continue
		}
		if line[0] == 'd' {
			dels++
			continue
		}
		lits, ok := parseLine(line)
		if !ok {
			fmt.Printf("bad proof line %d: %s\n", lineNo, line)
			fmt.Println("rup_check: FAIL (bad proof line)")
			os.Exit(1)
		}
		if !rup(lits) {
			fmt.Printf("NOT VERIFIED: lemma at proof line %d is not RUP\n", lineNo)
			fmt.Printf("rup_check: FAIL (lemma at proof line %d is not RUP)\n", lineNo)
			os.Exit(1)
		}
		lemmas++
		if len(lits) == 0 {
			sawEmpty = true
			break
		}
		addClause(lits)
	}
	ph.Close()
	if rootConflict {
		fmt.Printf("VERIFIED UNSAT: lemmas checked=%d deletions ignored=%d empty clause line=%v %.1fs\n",
			lemmas, dels, sawEmpty, time.Since(t0).Seconds())
		fmt.Printf("rup_check: PASS (%d clauses, %d lemmas checked by unit propagation, root conflict reached: the formula is unsatisfiable)\n", nOrig, lemmas)
		return
	}
	fmt.Printf("NOT VERIFIED: no root conflict (lemmas checked=%d)\n", lemmas)
	fmt.Println("rup_check: FAIL (no root conflict)")
	os.Exit(1)
}
