# Lists, up to conjugacy in S_n, the subgroups K of S_n of index at most MAXIDX that are 2-closed
# (K is the full stabilizer in S_n of the edge-weight vector that is constant exactly on K's orbits on the 2-subsets of {1..n}).
# Environment: TYPES_N = n, TYPES_MAXIDX = largest index to list, TYPES_METHOD = "classes" (all conjugacy classes of
# subgroups of S_n; used for n <= 9), "maximal" (recursion over MaximalSubgroupClassReps), or "both".
# Run:  TYPES_N=11 TYPES_MAXIDX=1847 TYPES_METHOD=maximal gap -q types_list.g
# Output lines (tab separated):
#   INFO <text>
#   ALL  <index> <order> <2-closed 1/0> <TwoClosure(K)=K: 1/0, or -1 if K intransitive>   one line per class of index <= MAXIDX
#   TYPE <method> <n> <index> <order> <point orbit sizes> <pair orbit sizes> <generators in cycle notation, space separated>
SizeScreen([100000, 24]);
NN := Int(GAPInfo.SystemEnvironment.TYPES_N);
MAXIDX := Int(GAPInfo.SystemEnvironment.TYPES_MAXIDX);
METHOD := GAPInfo.SystemEnvironment.TYPES_METHOD;
SS := SymmetricGroup(NN);
PAIRS := Combinations([1..NN], 2);
ORDSN := Size(SS);

PtOrbSizes := function(K)
  return SortedList(List(Orbits(K, [1..NN]), Length));
end;
PairOrbSizes := function(K)
  return SortedList(List(Orbits(K, PAIRS, OnSets), Length));
end;
Inv := function(K)
  return [Size(K), PtOrbSizes(K), PairOrbSizes(K)];
end;
# Order of the stabilizer in S_n of the edge-weight vector that takes a different value on each orbit of K on the
# 2-subsets (each orbit is fixed as a set); K is contained in it, K is "2-closed" iff the orders agree.
PAIRHOM := ActionHomomorphism(SS, PAIRS, OnSets);
PAIRIMG := Image(PAIRHOM);
ClosureOrder := function(K)
  local orbs, st, c;
  orbs := Orbits(Image(PAIRHOM, K), [1..Length(PAIRS)]);
  st := PAIRIMG;
  for c in orbs do
    if Size(st) = Size(K) then break; fi;
    st := Stabilizer(st, Set(c), OnSets);
  od;
  return Size(st);
end;
TypeIsTwoClosed := function(K)
  return ClosureOrder(K) = Size(K);
end;
# GAP's TwoClosure (ordered orbitals) exists only for transitive groups; 1/0 = K = TwoClosure(K) or not, -1 = not available
GapTwoClosureFlag := function(K)
  if not IsTransitive(K, [1..NN]) then return -1; fi;
  return (function(b) if b then return 1; fi; return 0; end)(Size(TwoClosure(K)) = Size(K));
end;
GenString := function(K)
  local gens;
  if Size(K) = 1 then return "()"; fi;
  gens := SmallGeneratingSet(K);
  return JoinStringsWithSeparator(List(gens, String), " ");
end;
Report := function(meth, K)
  local cl;
  cl := TypeIsTwoClosed(K);
  Print("ALL\t", ORDSN / Size(K), "\t", Size(K), "\t", (function(b) if b then return 1; fi; return 0; end)(cl), "\t", GapTwoClosureFlag(K), "\n");
  if cl then
    Print("TYPE\t", meth, "\t", NN, "\t", ORDSN / Size(K), "\t", Size(K), "\t",
          JoinStringsWithSeparator(List(PtOrbSizes(K), String), ","), "\t",
          JoinStringsWithSeparator(List(PairOrbSizes(K), String), ","), "\t", GenString(K), "\n");
  fi;
end;

RunClasses := function()
  local cc, c, K, count;
  cc := ConjugacyClassesSubgroups(SS);
  Print("INFO\tclasses: S_", NN, " has ", Length(cc), " conjugacy classes of subgroups\n");
  count := 0;
  for c in cc do
    K := Representative(c);
    if ORDSN / Size(K) <= MAXIDX then
      count := count + 1;
      Report("classes", K);
    fi;
  od;
  Print("INFO\tclasses: ", count, " classes of index <= ", MAXIDX, "\n");
end;

RunMaximal := function()
  local reps, buckets, queue, H, ms, M, idx, key, found, i, nmax, nrep;
  reps := [SS];
  buckets := [];  # list of [key, list of positions in reps]
  Add(buckets, [Inv(SS), [1]]);
  queue := [SS];
  nmax := 0;
  while Length(queue) > 0 do
    H := Remove(queue, 1);
    if 2 * (ORDSN / Size(H)) > MAXIDX then continue; fi;
    ms := MaximalSubgroupClassReps(H);
    nmax := nmax + 1;
    for M in ms do
      idx := ORDSN / Size(M);
      if idx > MAXIDX then continue; fi;
      key := Inv(M);
      found := false;
      for i in [1..Length(buckets)] do
        if buckets[i][1] = key then
          found := First(buckets[i][2], p -> IsConjugate(SS, reps[p], M));
          found := found <> fail;
          if not found then
            Add(reps, M); Add(buckets[i][2], Length(reps)); Add(queue, M);
            found := true;   # recorded as new
          fi;
          break;
        fi;
      od;
      if not found then
        # no bucket with this key: new class
        Add(reps, M); Add(buckets, [key, [Length(reps)]]); Add(queue, M);
      fi;
    od;
    Print("INFO\tmaximal: expanded subgroup of index ", ORDSN / Size(H), ", classes so far ", Length(reps), "\n");
  od;
  Print("INFO\tmaximal: ", Length(reps), " classes of index <= ", MAXIDX, " (", nmax, " subgroups expanded)\n");
  for M in reps do Report("maximal", M); od;
end;

Print("INFO\tn=", NN, " maxindex=", MAXIDX, " method=", METHOD, " GAP ", GAPInfo.Version, "\n");
if METHOD = "classes" or METHOD = "both" then RunClasses(); fi;
if METHOD = "maximal" or METHOD = "both" then RunMaximal(); fi;
Print("INFO\tdone\n");
QUIT_GAP(0);
