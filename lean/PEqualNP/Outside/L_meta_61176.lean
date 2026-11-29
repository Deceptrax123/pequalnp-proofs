import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Function.Defs
import PEqualNP.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_meta_61176

private def bitValue (b : Bool) : Int := if b then 1 else 0

private theorem walkParity {V : Type} {G : SimpleGraph V} (side : V → Bool)
    (flip : ∀ x y, G.Adj x y → side x ≠ side y)
    {x y : V} (w : G.Walk x y) :
    ((w.length : Int) + bitValue (side x)) % 2 = bitValue (side y) := by
  induction w with
  | nil =>
      next x => cases side x <;> simp [bitValue]
  | @cons x y z e w ih =>
      have ne := flip x y e
      change ((w.length : Int) + 1 + bitValue (side x)) % 2 = _
      cases hx : side x <;> cases hy : side y <;>
        simp only [hx, hy, ne_eq, not_true_eq_false, bitValue, Bool.false_eq_true,
          Bool.true_eq_false, ↓reduceIte] at ne ih ⊢ <;> omega

private theorem envelope {V I : Type} [Fintype I] [Nonempty I]
    (G : SimpleGraph V) (conn : G.Connected) (side : V → Bool)
    (flip : ∀ x y, G.Adj x y → side x ≠ side y)
    (pin : I → V) (h : I → Int)
    (sameSide : ∀ i, side (pin i) = false)
    (mod0 : ∀ i, h i % 2 = 0)
    (pair : ∀ i j, |h i - h j| ≤ (G.dist (pin i) (pin j) : Int)) :
    ∃ H : V → Int, (∀ i, H (pin i) = h i) ∧
      ∀ x y, G.Adj x y → |H x - H y| = 1 := by
  classical
  let terms (v : V) := Finset.univ.image (fun i => h i + (G.dist (pin i) v : Int))
  have nonempty (v : V) : (terms v).Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let H (v : V) := (terms v).min' (nonempty v)
  have upper (i : I) (v : V) : H v ≤ h i + (G.dist (pin i) v : Int) :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have attained (v : V) : ∃ i, h i + (G.dist (pin i) v : Int) = H v := by
    obtain ⟨i, _, eq⟩ := Finset.mem_image.mp (Finset.min'_mem (terms v) (nonempty v))
    exact ⟨i, eq⟩
  have parity (v : V) : H v % 2 = bitValue (side v) := by
    obtain ⟨i, eq⟩ := attained v
    obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist (pin i) v
    have pp := walkParity side flip p
    rw [sameSide i, hp] at pp
    change ((G.dist (pin i) v : Int) + 0) % 2 = _ at pp
    rw [← eq]
    have := mod0 i
    omega
  have along (x y : V) (e : G.Adj x y) : H y ≤ H x + 1 := by
    obtain ⟨i, eq⟩ := attained x
    have tri := conn.dist_triangle (u := pin i) (v := x) (w := y)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr e] at tri
    have hi := upper i y
    omega
  refine ⟨H, ?_, ?_⟩
  · intro i
    have up := upper i (pin i)
    rw [SimpleGraph.dist_self] at up
    obtain ⟨j, eq⟩ := attained (pin i)
    have p := (abs_le.mp (pair j i)).1
    omega
  · intro x y e
    have xy := along x y e
    have yx := along y x e.symm
    have px := parity x
    have py := parity y
    have ne := flip x y e
    have hn : H x ≠ H y := by
      intro hEq
      rw [hEq, py] at px
      cases hx : side x <;> cases hy : side y <;> simp [hx, hy, bitValue] at ne px
    rw [abs_eq (show (0 : Int) ≤ 1 by decide)]
    omega

private def Majority {I A : Type} (m : I → A → A → A → A) : Prop :=
  ∀ i a b, m i a a b = a ∧ m i a b a = a ∧ m i b a a = a

private theorem glue {I A : Type} [DecidableEq I]
    (m : I → A → A → A → A) (hm : Majority m)
    (T : (I → A) → Prop) (closed : ∀ f g h, T f → T g → T h → T (fun i => m i (f i) (g i) (h i)))
    (exists_t : ∃ f, T f) (a : I → A) (S : Finset I)
    (pairs : ∀ i ∈ S, ∀ j ∈ S, ∃ f, T f ∧ f i = a i ∧ f j = a j) :
    ∃ f, T f ∧ ∀ i ∈ S, f i = a i := by
  revert pairs
  induction S using Finset.strongInductionOn
  rename_i S ih
  intro pairs
  by_cases large : 2 < S.card
  · obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp large
    have small (x : I) (hx : x ∈ S) :
        ∃ f, T f ∧ ∀ y ∈ S.erase x, f y = a y :=
      ih _ (Finset.erase_ssubset hx) (by
        intro u hu v hv
        exact pairs u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
    obtain ⟨f,hf,af⟩ := small i hi
    obtain ⟨g,hg,ag⟩ := small j hj
    obtain ⟨h,hh,ah⟩ := small k hk
    refine ⟨fun l => m l (f l) (g l) (h l), closed f g h hf hg hh, ?_⟩
    intro l hl
    change m l (f l) (g l) (h l) = a l
    by_cases li : l = i
    · subst l
      rw [ag i (Finset.mem_erase.mpr ⟨ij,hi⟩), ah i (Finset.mem_erase.mpr ⟨ik,hi⟩)]
      exact (hm i (a i) (f i)).2.2
    · rw [af l (Finset.mem_erase.mpr ⟨li,hl⟩)]
      by_cases lj : l = j
      · subst l
        rw [ah j (Finset.mem_erase.mpr ⟨jk,hj⟩)]
        exact (hm j (a j) (g j)).2.1
      · rw [ag l (Finset.mem_erase.mpr ⟨lj,hl⟩)]
        exact (hm l (a l) (h l)).1
  · have sm : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases sm with h0 | h1 | h2
    · obtain ⟨f,hf⟩ := exists_t
      have e : S = ∅ := Finset.card_eq_zero.mp h0
      subst S
      exact ⟨f,hf,by simp⟩
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h1
      obtain ⟨f,hf,hi,_⟩ := pairs i (by simp) i (by simp)
      exact ⟨f,hf,by simpa using hi⟩
    · obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp h2
      obtain ⟨f,hf,hi,hj⟩ := pairs i (by simp) j (by simp)
      exact ⟨f,hf,by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl|rfl
        · exact hi
        · exact hj⟩

private abbrev PairRel (I A : Type) := I → A → I → A → Prop

private def ClosedPair {I A : Type} (m : I → A → A → A → A) (R : PairRel I A) : Prop :=
  ∀ i j a b c x y z, R i a j x → R i b j y → R i c j z → R i (m i a b c) j (m j x y z)

private def SymmetricPair {I A : Type} (R : PairRel I A) : Prop :=
  ∀ i a j b, R i a j b → R j b i a

private def DiagonalPair {I A : Type} (R : PairRel I A) : Prop :=
  ∀ i a b, R i a i b → a = b

private def PathPair {I A : Type} (R : PairRel I A) : Prop :=
  ∀ i a j b, R i a j b → ∀ k, ∃ c, R i a k c ∧ R k c j b

private def PartialPair {I A : Type} (R : PairRel I A) (S : Finset I) (f : I → A) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, R i (f i) j (f j)

private theorem firstDiagonal {I A : Type} {R : PairRel I A}
    (dg : DiagonalPair R) (path : PathPair R) {i j : I} {a b : A} (h : R i a j b) :
    R i a i a := by
  obtain ⟨c,hc,_⟩ := path i a j b h i
  rwa [← dg i a c hc] at hc

private theorem growPartial {I A : Type} [DecidableEq I]
    (m : I → A → A → A → A) (hm : Majority m)
    (R : PairRel I A) (closed : ClosedPair m R) (symm : SymmetricPair R)
    (dg : DiagonalPair R) (path : PathPair R)
    (exists_diag : ∃ i a, R i a i a)
    (k : I) (S : Finset I) (f : I → A) (hf : PartialPair R S f) :
    ∃ c, R k c k c ∧ ∀ i ∈ S, R k c i (f i) := by
  classical
  let T (g : I → A) := ∃ c, R k c k c ∧ ∀ i, R k c i (g i)
  have background {c : A} (diag : R k c k c) : ∃ g : I → A, ∀ i, R k c i (g i) := by
    have point (i : I) : ∃ a, R k c i a := by
      obtain ⟨a,h,_⟩ := path k c k c diag i
      exact ⟨a,h⟩
    choose f hf using point
    exact ⟨f,hf⟩
  have witness : ∃ g, T g := by
    obtain ⟨i,a,hi⟩ := exists_diag
    obtain ⟨c,hc,_⟩ := path i a i a hi k
    have diag := firstDiagonal dg path (symm i a k c hc)
    obtain ⟨g,hg⟩ := background diag
    exact ⟨g,c,diag,hg⟩
  have closedT : ∀ f g h, T f → T g → T h → T (fun i => m i (f i) (g i) (h i)) := by
    rintro f g h ⟨a,da,ha⟩ ⟨b,db,hb⟩ ⟨c,dc,hc⟩
    exact ⟨m k a b c, closed k k a b c a b c da db dc,
      fun i => closed k i a b c (f i) (g i) (h i) (ha i) (hb i) (hc i)⟩
  have pairs : ∀ i ∈ S, ∀ j ∈ S, ∃ g, T g ∧ g i = f i ∧ g j = f j := by
    intro i hi j hj
    obtain ⟨c,hic,hcj⟩ := path i (f i) j (f j) (hf i hi j hj) k
    have hci := symm i (f i) k c hic
    have diag := firstDiagonal dg path hcj
    obtain ⟨g,hg⟩ := background diag
    let v (l : I) := if l = i ∨ l = j then f l else g l
    have valid : T v := by
      refine ⟨c,diag,?_⟩
      intro l
      by_cases yes : l = i ∨ l = j
      · rw [show v l = f l by simp [v,yes]]
        rcases yes with rfl|rfl
        · exact hci
        · exact hcj
      · simpa [v,yes] using hg l
    exact ⟨v,valid,by simp [v],by simp [v]⟩
  obtain ⟨g,⟨c,diag,hg⟩,agree⟩ := glue m hm T closedT witness f S pairs
  exact ⟨c,diag,fun i hi => agree i hi ▸ hg i⟩

private def FullPair {I A : Type} (R : PairRel I A) (f : I → A) : Prop :=
  ∀ i j, R i (f i) j (f j)

private theorem complete {I A : Type} [DecidableEq I] [Fintype I]
    (m : I → A → A → A → A) (hm : Majority m)
    (R : PairRel I A) (closed : ClosedPair m R) (symm : SymmetricPair R)
    (dg : DiagonalPair R) (path : PathPair R)
    (exists_diag : ∃ i a, R i a i a)
    (S : Finset I) (f : I → A) (hf : PartialPair R S f) :
    ∃ g, FullPair R g ∧ ∀ i ∈ S, g i = f i := by
  classical
  have fill (T : Finset I) : ∃ g, PartialPair R (T ∪ S) g ∧ ∀ i ∈ S, g i = f i := by
    induction T using Finset.induction_on with
    | empty =>
        exact ⟨f,by simpa using hf,by simp⟩
    | @insert k U hku ih =>
        obtain ⟨g,hg,agree⟩ := ih
        by_cases inS : k ∈ U ∪ S
        · refine ⟨g,?_,agree⟩
          simpa only [Finset.insert_union, Finset.insert_eq_of_mem inS] using hg
        · obtain ⟨c,diag,hc⟩ := growPartial m hm R closed symm dg path exists_diag k (U ∪ S) g hg
          let v (j : I) := if j = k then c else g j
          have preserve (i : I) (hi : i ∈ U ∪ S) : v i = g i := by
            have ne : i ≠ k := fun h => inS (h ▸ hi)
            simp [v,ne]
          have new : PartialPair R (insert k (U ∪ S)) v := by
            intro i hi j hj
            rcases Finset.mem_insert.mp hi with eqi | hiU
            · subst i
              rcases Finset.mem_insert.mp hj with eqj | hjU
              · subst j
                simpa [v] using diag
              · rw [preserve j hjU]
                simpa [v] using hc j hjU
            · rcases Finset.mem_insert.mp hj with eqj | hjU
              · subst j
                rw [preserve i hiU]
                simpa [v] using symm k c i (g i) (hc i hiU)
              · rw [preserve i hiU, preserve j hjU]
                exact hg i hiU j hjU
          exact ⟨v,by simpa only [Finset.insert_union] using new,fun i hi =>
            (preserve i (Finset.mem_union_right _ hi)).trans (agree i hi)⟩
  obtain ⟨g,hg,agree⟩ := fill Finset.univ
  exact ⟨g,fun i j => hg i (by simp) j (by simp),agree⟩

private def refinePairs {I A : Type} (R : PairRel I A) : PairRel I A :=
  fun i a j b => R i a j b ∧ ∀ k, ∃ c, R i a k c ∧ R k c j b

private def iteratePairs {I A : Type} (R : PairRel I A) : Nat → PairRel I A
  | 0 => R
  | t+1 => refinePairs (iteratePairs R t)

private theorem step_symmetric {I A : Type} {R : PairRel I A}
    (h : SymmetricPair R) : SymmetricPair (refinePairs R) := by
  rintro i a j b ⟨hab,ext⟩
  refine ⟨h i a j b hab, ?_⟩
  intro k
  obtain ⟨c,h1,h2⟩ := ext k
  exact ⟨c,h k c j b h2,h i a k c h1⟩

private theorem step_diagonal {I A : Type} {R : PairRel I A}
    (h : DiagonalPair R) : DiagonalPair (refinePairs R) :=
  fun i a b hab => h i a b hab.1

private theorem step_closed {I A : Type} {m : I → A → A → A → A} {R : PairRel I A}
    (h : ClosedPair m R) : ClosedPair m (refinePairs R) := by
  rintro i j a b c x y z ⟨h1,s1⟩ ⟨h2,s2⟩ ⟨h3,s3⟩
  refine ⟨h i j a b c x y z h1 h2 h3, ?_⟩
  intro k
  obtain ⟨u,hu,hu'⟩ := s1 k
  obtain ⟨v,hv,hv'⟩ := s2 k
  obtain ⟨w,hw,hw'⟩ := s3 k
  exact ⟨m k u v w, h i k a b c u v w hu hv hw, h k j u v w x y z hu' hv' hw'⟩

private theorem stable_trace {I A : Type} (R : PairRel I A) (t : Nat) (h : I → A) :
    FullPair (iteratePairs R t) h ↔ FullPair R h := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [← ih]
      constructor
      · intro full i j
        exact (full i j).1
      · intro full i j
        exact ⟨full i j,fun k => ⟨h k,full i k,full k j⟩⟩

private theorem stabilized {I A : Type} [Fintype I] [Fintype A] (R : PairRel I A) :
    PathPair (iteratePairs R (Fintype.card ((I × A) × (I × A)))) := by
  classical
  let E := (I × A) × (I × A)
  let N := Fintype.card E
  let U (t : Nat) : Finset E := Finset.univ.filter
    fun x => iteratePairs R t x.1.1 x.1.2 x.2.1 x.2.2
  have sub (t : Nat) : U (t+1) ⊆ U t :=
    fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.1⟩
  have match_rel (t : Nat) (he : U t = U (t+1)) :
      iteratePairs R t = iteratePairs R (t+1) := by
    funext i a j b
    apply propext
    have e : ((i,a),(j,b)) ∈ U t ↔ ((i,a),(j,b)) ∈ U (t+1) := by rw [he]
    simpa [U] using e
  have repeats {t : Nat} (h : iteratePairs R t = iteratePairs R (t+1)) (k : Nat) :
      iteratePairs R (t+k) = iteratePairs R (t+k+1) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
        change refinePairs (iteratePairs R (t+k)) =
          refinePairs (iteratePairs R (t+k+1))
        exact congrArg (fun r => refinePairs r) ih
  by_contra bad
  have unequal (t : Nat) (ht : t ≤ N) : U t ≠ U (t+1) := by
    intro equal
    have h := repeats (match_rel t equal) (N-t)
    rw [show t + (N-t)=N by omega] at h
    apply bad
    intro i a j b hh
    exact (h ▸ hh).2
  have cardStep (t : Nat) (ht : t ≤ N) : (U (t+1)).card < (U t).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub t, Ne.symm (unequal t ht)⟩)
  have pop (t : Nat) (ht : t ≤ N+1) : (U t).card + t ≤ N := by
    induction t with
    | zero =>
        simpa [N] using Finset.card_le_card (Finset.subset_univ (U 0))
    | succ t ih =>
        have a := ih (by omega)
        have b := cardStep t (by omega)
        omega
  have := pop (N+1) (by omega)
  omega

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

private abbrev Gates := List Gate

private def legal (n : Nat) (p : Gates) : Prop :=
  Monotone2 ⟨p,0⟩ ∧ ReadsBack n ⟨p,0⟩

private def extendsGates (p q : Gates) : Prop := ∃ t, q = p ++ t

private theorem pref_refl (p : Gates) : extendsGates p p := ⟨[],by simp⟩

private theorem pref_trans {p q r : Gates} (h₁ : extendsGates p q) (h₂ : extendsGates q r) : extendsGates p r := by
  obtain ⟨a,rfl⟩ := h₁
  obtain ⟨b,rfl⟩ := h₂
  exact ⟨a++b, by simp⟩

private theorem pref_len {p q : Gates} (h : extendsGates p q) : p.length ≤ q.length := by
  obtain ⟨t,rfl⟩ := h
  simp

private def wires (p : Gates) (bits : List Bool) : List Bool := (⟨p,0⟩ : Circuit).wires bits

private def read (p : Gates) (bits : List Bool) (i : Nat) : Bool := (wires p bits).getD i false

private def gateValue (s : List Bool) (g : Gate) : Bool := g.op.eval (g.inputs.map (fun i => s.getD i false))

private theorem wires_append (p q : Gates) (bits : List Bool) :
    wires (p++q) bits = (q.foldl (fun s g => s++[gateValue s g]) (wires p bits)) := by
  simp [wires, Circuit.wires, List.foldl_append, gateValue]

private theorem wires_one (p : Gates) (bits : List Bool) (g : Gate) :
    wires (p++[g]) bits = wires p bits ++ [gateValue (wires p bits) g] := by
  rw [wires_append]
  rfl

private theorem wires_len (p : Gates) (bits : List Bool) :
    (wires p bits).length = bits.length + p.length := by
  induction p using List.reverseRecOn with
  | nil => simp [wires, Circuit.wires]
  | append_singleton p g ih =>
      rw [wires_one]
      simp [ih, Nat.add_assoc]

private theorem wires_prefix {p q : Gates} (h : extendsGates p q) (bits : List Bool) :
    ∃ t, wires q bits = wires p bits ++ t := by
  obtain ⟨t,rfl⟩ := h
  rw [wires_append]
  generalize wires p bits = s
  induction t generalizing s with
  | nil => exact ⟨[],by simp⟩
  | cons g t ih =>
      obtain ⟨u,hu⟩ := ih (s++[gateValue s g])
      exact ⟨[gateValue s g]++u, by simpa [List.foldl_cons] using hu⟩

private theorem read_prefix {p q : Gates} (h : extendsGates p q) (bits : List Bool) {i : Nat}
    (hi : i < bits.length + p.length) : read q bits i = read p bits i := by
  obtain ⟨t,e⟩ := wires_prefix h bits
  unfold read
  rw [e, List.getD_append _ _ _ _ (by simpa [wires_len] using hi)]

private theorem read_last (p : Gates) (bits : List Bool) (g : Gate) :
    read (p++[g]) bits (bits.length+p.length) = gateValue (wires p bits) g := by
  unfold read
  rw [wires_one, List.getD_append_right _ _ _ _ (by rw [wires_len])]
  simp [wires_len]

private theorem append_legal {n : Nat} {p : Gates} (h : legal n p) (g : Gate)
    (kind : g.op = .and ∨ g.op = .or) (wide : g.inputs.length ≤ 2)
    (back : ∀ i ∈ g.inputs, i < n+p.length) : legal n (p++[g]) := by
  refine ⟨?_,?_⟩
  · intro k hk
    rcases List.mem_append.mp hk with old | added
    · exact h.1 k old
    · simp only [List.mem_singleton] at added
      subst k
      exact ⟨by simpa using kind,wide⟩
  · intro j hj i hi
    by_cases old : j < p.length
    · change i ∈ ((p++[g]).getD j ⟨.or, []⟩).inputs at hi
      rw [List.getD_append _ _ _ _ old] at hi
      exact h.2 j old i hi
    · have j_eq : j = p.length := by
        simp only [List.length_append, List.length_singleton] at hj
        omega
      subst j
      change i ∈ ((p++[g]).getD p.length ⟨.or, []⟩).inputs at hi
      rw [List.getD_append_right _ _ _ _ (by rfl)] at hi
      exact back i (by simpa using hi)

private inductive BExpr
  | wire (i : Nat)
  | const (b : Bool)
  | bin (conjunction : Bool) (a b : BExpr)

private def BExpr.eval (v : Nat → Bool) : BExpr → Bool
  | .wire i => v i
  | .const b => b
  | .bin c a b => if c then a.eval v && b.eval v else a.eval v || b.eval v

private def BExpr.cost : BExpr → Nat
  | .wire _ => 0
  | .const _ => 1
  | .bin _ a b => a.cost + b.cost + 1

private def BExpr.bounded (n : Nat) : BExpr → Prop
  | .wire i => i < n
  | .const _ => True
  | .bin _ a b => a.bounded n ∧ b.bounded n

private theorem bounded_mono {e : BExpr} {n m : Nat} (le : n ≤ m) (h : e.bounded n) :
    e.bounded m := by
  induction e with
  | wire i => exact lt_of_lt_of_le h le
  | const => trivial
  | bin c a b ia ib => exact ⟨ia h.1,ib h.2⟩

private theorem eval_congr {e : BExpr} {v w : Nat → Bool} {n : Nat}
    (he : e.bounded n) (eq : ∀ i < n, v i = w i) : e.eval v = e.eval w := by
  induction e with
  | wire i => exact eq i he
  | const b => rfl
  | bin c a b ia ib =>
      simp only [BExpr.eval,ia he.1,ib he.2]

private theorem compile (n : Nat) (p : Gates) (allow : legal n p) (e : BExpr)
    (bound : e.bounded (n+p.length)) :
    ∃ q : Gates, ∃ o : Nat, extendsGates p q ∧ legal n q ∧ q.length ≤ p.length+e.cost ∧
      o < n+q.length ∧ ∀ bits : List Bool, bits.length = n →
        read q bits o = e.eval (read p bits) := by
  induction e generalizing p with
  | wire i =>
      exact ⟨p,i,pref_refl p,allow,by simp [BExpr.cost],bound,fun _ _ => rfl⟩
  | const b =>
      let g : Gate := ⟨if b then .and else .or,[]⟩
      have kind : g.op = .and ∨ g.op = .or := by cases b <;> simp [g]
      refine ⟨p++[g],n+p.length,⟨[g],rfl⟩,append_legal allow g kind (by simp [g]) (by simp [g]),
        by simp [BExpr.cost],by simp,?_⟩
      intro bits len
      rw [← len,read_last]
      cases b <;> rfl
  | bin c a b ia ib =>
      obtain ⟨q,x,pq,lq,lx,bx,ex⟩ := ia p allow bound.1
      obtain ⟨r,y,qr,lr,ly,by',ey⟩ := ib q lq
        (bounded_mono (Nat.add_le_add_left (pref_len pq) n) bound.2)
      let g : Gate := ⟨if c then .and else .or,[x,y]⟩
      have kind : g.op = .and ∨ g.op = .or := by cases c <;> simp [g]
      have bxr : x < n+r.length := by have := pref_len qr; omega
      have back : ∀ i ∈ g.inputs, i < n+r.length := by
        simp only [g,List.mem_cons,List.not_mem_nil,or_false]
        rintro i (rfl|rfl)
        · exact bxr
        · exact by'
      refine ⟨r++[g],n+r.length,pref_trans (pref_trans pq qr) ⟨[g],rfl⟩,
        append_legal lr g kind (by simp [g]) back,?_,by simp,?_⟩
      · simp only [List.length_append,List.length_singleton,BExpr.cost]
        omega
      · intro bits len
        have xv : read r bits x = a.eval (read p bits) :=
          (read_prefix qr bits (by simpa [len] using bx)).trans (ex bits len)
        have yv : read r bits y = b.eval (read p bits) := (ey bits len).trans
          (eval_congr bound.2 (fun _ hi => read_prefix pq bits (by simpa [len] using hi)))
        rw [← len,read_last]
        cases c <;> simp [g,gateValue,GateOp.eval,BExpr.eval,read] at xv yv ⊢ <;>
          simpa [xv,yv]

private theorem compileFamilyOn {I : Type} [DecidableEq I] (S : Finset I)
    (n : Nat) (p : Gates) (allow : legal n p) (e : I → BExpr) (cap : Nat)
    (bounded : ∀ i ∈ S, (e i).bounded (n+p.length))
    (cheap : ∀ i ∈ S, (e i).cost ≤ cap) :
    ∃ q : Gates, ∃ w : I → Nat, extendsGates p q ∧ legal n q ∧
      q.length ≤ p.length+S.card*cap ∧ (∀ i ∈ S, w i < n+q.length) ∧
      ∀ (bits : List Bool), bits.length = n →
        ∀ i ∈ S, read q bits (w i) = (e i).eval (read p bits) := by
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨p,fun _ => 0,pref_refl p,allow, by simp, by simp, by simp⟩
  | @insert i T hi ih =>
      have mem (j : I) (h : j ∈ T) : j ∈ insert i T := Finset.mem_insert_of_mem h
      obtain ⟨q,w,pq,lq,szq,bw,evw⟩ := ih (fun j hj => bounded j (mem j hj))
        (fun j hj => cheap j (mem j hj))
      have bi := bounded i (Finset.mem_insert_self i T)
      obtain ⟨r,o,qr,lr,szr,bo,evo⟩ := compile n q lq (e i)
        (bounded_mono (Nat.add_le_add_left (pref_len pq) n) bi)
      let w' (j : I) := if j=i then o else w j
      refine ⟨r,w',pref_trans pq qr,lr,?_,?_,?_⟩
      · have ci := cheap i (Finset.mem_insert_self i T)
        rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
        omega
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hT
        · simpa [w'] using bo
        · have ne : j≠i := fun e => hi (e ▸ hT)
          have b := bw j hT
          have len := pref_len qr
          simpa [w',ne] using (show w j < n+r.length by omega)
      · intro bits len j hj
        rcases Finset.mem_insert.mp hj with rfl|hT
        · simp only [w',if_pos rfl]
          exact (evo bits len).trans
            (eval_congr bi (fun _ h => read_prefix pq bits (by simpa [len] using h)))
        · have ne : j≠i := fun e => hi (e ▸ hT)
          simp only [w',if_neg ne]
          exact (read_prefix qr bits (by simpa [len] using bw j hT)).trans (evw bits len j hT)

private theorem legal_empty (n : Nat) : legal n [] := by
  constructor <;> simp [Monotone2,ReadsBack]

private def BExpr.fold (conj : Bool) : List BExpr → BExpr
  | [] => .const conj
  | e::es => .bin conj e (BExpr.fold conj es)

private theorem fold_bound (conj : Bool) (l : List BExpr) (n : Nat)
    (h : ∀ e ∈ l, e.bounded n) : (BExpr.fold conj l).bounded n := by
  induction l with
  | nil => trivial
  | cons e es ih =>
      exact ⟨h e (by simp), ih (fun q hq => h q (by simp [hq]))⟩

private theorem fold_cost (conj : Bool) (l : List BExpr) (cap : Nat)
    (h : ∀ e ∈ l, e.cost ≤ cap) : (BExpr.fold conj l).cost ≤ 1+l.length*(cap+1) := by
  induction l with
  | nil => simp [BExpr.fold,BExpr.cost]
  | cons e es ih =>
      have h1 := h e (by simp)
      have h2 := ih (fun f hf => h f (by simp [hf]))
      simp only [BExpr.fold,BExpr.cost,List.length_cons,Nat.succ_mul]
      omega

private theorem and_value (l : List BExpr) (v : Nat → Bool) :
    (BExpr.fold true l).eval v = true ↔ ∀ e ∈ l, e.eval v = true := by
  induction l <;> simp_all [BExpr.fold,BExpr.eval]

private theorem or_value (l : List BExpr) (v : Nat → Bool) :
    (BExpr.fold false l).eval v = true ↔ ∃ e ∈ l, e.eval v = true := by
  induction l <;> simp_all [BExpr.fold,BExpr.eval]

private noncomputable def allE {I : Type} [Fintype I] (f : I → BExpr) : BExpr :=
  BExpr.fold true (Finset.univ.toList.map f)

private noncomputable def anyE {I : Type} [Fintype I] (f : I → BExpr) : BExpr :=
  BExpr.fold false (Finset.univ.toList.map f)

private theorem allE_bound {I : Type} [Fintype I] (f : I → BExpr) (n : Nat)
    (h : ∀ i, (f i).bounded n) : (allE f).bounded n := by
  apply fold_bound
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  exact h i

private theorem anyE_bound {I : Type} [Fintype I] (f : I → BExpr) (n : Nat)
    (h : ∀ i, (f i).bounded n) : (anyE f).bounded n := by
  apply fold_bound
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  exact h i

private theorem allE_cost {I : Type} [Fintype I] (f : I → BExpr) (d : Nat)
    (h : ∀ i, (f i).cost ≤ d) : (allE f).cost ≤ 1+Fintype.card I*(d+1) := by
  simpa [allE] using fold_cost true (Finset.univ.toList.map f) d (by
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact h i)

private theorem anyE_cost {I : Type} [Fintype I] (f : I → BExpr) (d : Nat)
    (h : ∀ i, (f i).cost ≤ d) : (anyE f).cost ≤ 1+Fintype.card I*(d+1) := by
  simpa [anyE] using fold_cost false (Finset.univ.toList.map f) d (by
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact h i)

private theorem allE_value {I : Type} [Fintype I] (f : I → BExpr) (v : Nat → Bool) :
    (allE f).eval v = true ↔ ∀ i, (f i).eval v = true := by
  rw [allE,and_value]
  constructor
  · intro h i
    exact h _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  · intro h e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact h i

private theorem anyE_value {I : Type} [Fintype I] (f : I → BExpr) (v : Nat → Bool) :
    (anyE f).eval v = true ↔ ∃ i, (f i).eval v = true := by
  rw [anyE,or_value]
  constructor
  · rintro ⟨e,he,h⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact ⟨i,h⟩
  · rintro ⟨i,h⟩
    exact ⟨f i,List.mem_map.mpr ⟨i,by simp,rfl⟩,h⟩

private abbrev Entry (I A : Type) := (I × A) × (I × A)

private noncomputable def roundE {I A : Type} [Fintype I] [Fintype A]
    (w : Entry I A → Nat) (x : Entry I A) : BExpr :=
  .bin true (.wire (w x)) (allE fun k : I => anyE fun c : A =>
    .bin true (.wire (w (x.1,(k,c)))) (.wire (w ((k,c),x.2))))

private def roundCap (i a : Nat) : Nat := 2+i*(2+2*a)

private theorem roundE_bound {I A : Type} [Fintype I] [Fintype A]
    (w : Entry I A → Nat) (n : Nat) (h : ∀ x, w x < n) (x : Entry I A) :
    (roundE w x).bounded n := by
  refine ⟨h x, allE_bound _ _ (fun k => anyE_bound _ _ (fun c => ?_))⟩
  exact ⟨h _,h _⟩

private theorem roundE_cost {I A : Type} [Fintype I] [Fintype A] (w : Entry I A → Nat)
    (x : Entry I A) : (roundE w x).cost ≤ roundCap (Fintype.card I) (Fintype.card A) := by
  unfold roundE roundCap
  have bound := allE_cost (fun k : I => anyE fun c : A =>
    BExpr.bin true (.wire (w (x.1,(k,c)))) (.wire (w ((k,c),x.2))))
    (1+Fintype.card A*2) (fun k => anyE_cost _ 1 (by simp [BExpr.cost]))
  have eq : 1+Fintype.card A*2+1 = 2+2*Fintype.card A := by omega
  rw [eq] at bound
  simp only [BExpr.cost,Nat.zero_add]
  omega

private theorem roundE_value {I A : Type} [Fintype I] [Fintype A]
    (w : Entry I A → Nat) (v : Nat → Bool) (i j : I) (a b : A) :
    (roundE w ((i,a),(j,b))).eval v = true ↔
      refinePairs (fun i a j b => v (w ((i,a),(j,b))) = true) i a j b := by
  simp only [roundE,BExpr.eval,if_true,Bool.and_eq_true,allE_value,anyE_value,refinePairs]

private theorem compileRounds {I A : Type} [Fintype I] [Fintype A]
    (n : Nat) (p : Gates) (allow : legal n p)
    (w : Entry I A → Nat) (bnd : ∀ x, w x < n+p.length)
    (R : List Bool → PairRel I A)
    (init : ∀ bits, bits.length=n → ∀ i a j b,
      read p bits (w ((i,a),(j,b))) = true ↔ R bits i a j b) (t : Nat) :
    ∃ q : Gates, ∃ out : Entry I A → Nat, extendsGates p q ∧ legal n q ∧
      q.length ≤ p.length+t*(Fintype.card (Entry I A)*roundCap (Fintype.card I) (Fintype.card A)) ∧
      (∀ x, out x < n+q.length) ∧
      ∀ bits, bits.length=n → ∀ i a j b,
        read q bits (out ((i,a),(j,b))) = true ↔ iteratePairs (R bits) t i a j b := by
  classical
  induction t with
  | zero => exact ⟨p,w,pref_refl p,allow,by simp,bnd,init⟩
  | succ t ih =>
      obtain ⟨q,old,pq,lq,sq,bq,eq⟩ := ih
      let c := roundCap (Fintype.card I) (Fintype.card A)
      obtain ⟨r,new,qr,lr,sr,br,er⟩ := compileFamilyOn Finset.univ n q lq (roundE old) c
        (fun x _ => roundE_bound old _ bq x) (fun x _ => roundE_cost old x)
      refine ⟨r,new,pref_trans pq qr,lr,?_,fun x => br x (by simp),?_⟩
      · rw [Nat.succ_mul]
        simp only [Finset.card_univ,c] at sr
        omega
      · intro bits len i a j b
        rw [er bits len _ (by simp),roundE_value]
        simp only [iteratePairs,refinePairs,eq bits len]

private structure Walls where
  n : Nat
  p : Nat
  d : Nat
  q : Nat
  K : Nat
  G : SimpleGraph (Fin n)
  side : Fin n → Bool
  root : Fin n
  tip : Fin (p+1) → Fin n
  u : Fin q → Fin (p+1)
  v : Fin q → Fin (p+1)
  lev : Fin (p+1) → Fin (d+1) → Int

private abbrev Walls.P (X : Walls) := Fin (X.p+1)
private abbrev Walls.J (X : Walls) := Fin (X.d+1)
private abbrev Walls.W (X : Walls) := Fin (2*X.K+1)
private abbrev Walls.Q (X : Walls) := Fin X.q

private def Walls.unary (X : Walls) (A : X.P → X.J → Bool) (i : X.P) (a : X.J) : Prop :=
  A i a = true ∧ |6*(X.lev i a)| ≤ (X.G.dist X.root (X.tip i) : Int)

private def Walls.menu (X : Walls) (M : X.Q → X.W → Bool) (e : X.Q) (z : Int) : Prop :=
  ∃ k : X.W, z=(k.val : Int)-X.K ∧ M e k=true

private def Walls.initial (X : Walls) (A : X.P → X.J → Bool) (M : X.Q → X.W → Bool) :
    PairRel X.P X.J :=
  fun i a j b => X.unary A i a ∧ X.unary A j b ∧ (i=j → a=b) ∧
    |6*(X.lev i a-X.lev j b)| ≤ (X.G.dist (X.tip i) (X.tip j) : Int) ∧
    (∀ e, X.u e=i → X.v e=j → X.menu M e (X.lev j b-X.lev i a)) ∧
    (∀ e, X.u e=j → X.v e=i → X.menu M e (X.lev i a-X.lev j b))

private def Walls.good (X : Walls) (A : X.P → X.J → Bool) (M : X.Q → X.W → Bool)
    (a : X.P → X.J) : Prop :=
  (∀ i, A i (a i)=true) ∧
  ∃ (H : Fin X.n → Int) (f : Fin X.n → Fin 3) (mid : X.Q → Fin 3),
    H X.root=0 ∧ (∀ x, H x % 3 = ((f x).val : Int)) ∧
    (∀ x y, X.G.Adj x y → |H x-H y|=1) ∧ (∀ i, H (X.tip i)=6*X.lev i (a i)) ∧
    ∀ e, mid e ≠ f (X.tip (X.u e)) ∧ mid e ≠ f (X.tip (X.v e)) ∧
      X.menu M e (X.lev (X.v e) (a (X.v e))-X.lev (X.u e) (a (X.u e)))

private theorem initSymm (X : Walls) (A : X.P → X.J → Bool) (M : X.Q → X.W → Bool) :
    SymmetricPair (X.initial A M) := by
  rintro i a j b ⟨ha,hb,eq,dist,forw,back⟩
  refine ⟨hb,ha,fun h => (eq h.symm).symm,?_,back,forw⟩
  rw [show 6*(X.lev j b-X.lev i a) = -(6*(X.lev i a-X.lev j b)) by omega,
    abs_neg,SimpleGraph.dist_comm]
  exact dist

private theorem initDiag (X : Walls) (A : X.P → X.J → Bool) (M : X.Q → X.W → Bool) :
    DiagonalPair (X.initial A M) :=
  fun i a b value => value.2.2.1 rfl

private theorem distBound {V : Type} {G : SimpleGraph V} (conn : G.Connected) (H : V → Int)
    (walks : ∀ x y, G.Adj x y → |H x-H y|=1) (x y : V) :
    |H x-H y| ≤ (G.dist x y : Int) := by
  have walkBound {x y : V} (w : G.Walk x y) : |H x-H y| ≤ (w.length : Int) := by
    induction w with
    | nil => simp
    | @cons x y z e w ih =>
        change |H x-H z| ≤ (w.length : Int)+1
        calc
          |H x-H z| = |(H x-H y)+(H y-H z)| := by congr 1 <;> omega
          _ ≤ |H x-H y|+|H y-H z| := abs_add_le _ _
          _ ≤ (w.length : Int)+1 := by rw [walks x y e]; omega
  obtain ⟨w,eq⟩ := conn.exists_walk_length_eq_dist x y
  rw [← eq]
  exact walkBound w

private theorem initial_good (X : Walls) (connected : X.G.Connected)
    (atRoot : X.side X.root=false) (opposite : ∀ a b, X.G.Adj a b → X.side a ≠ X.side b)
    (atTips : ∀ i, X.side (X.tip i)=false)
    (A : X.P → X.J → Bool) (M : X.Q → X.W → Bool) (a : X.P → X.J) :
    FullPair (X.initial A M) a ↔ X.good A M a := by
  constructor
  · intro h
    have base (i : X.P) : X.unary A i (a i) := (h i i).1
    let v : Option X.P → Fin X.n
      | none => X.root
      | some i => X.tip i
    let level : Option X.P → Int
      | none => 0
      | some i => 6*X.lev i (a i)
    have even (i : Option X.P) : level i % 2 = 0 := by cases i <;> dsimp [level] <;> omega
    have same (i : Option X.P) : X.side (v i) = false := by
      cases i with
      | none => exact atRoot
      | some i => exact atTips i
    have pair (i j : Option X.P) : |level i-level j| ≤ (X.G.dist (v i) (v j) : Int) := by
      cases i <;> cases j
      · simp [v,level]
      · simpa [v,level] using (base _).2
      · rw [SimpleGraph.dist_comm]
        simpa [v,level] using (base _).2
      · rename_i i j
        simpa [v,level,mul_sub] using (h i j).2.2.2.1
    obtain ⟨H,hpin,hedge⟩ := envelope X.G connected X.side opposite v level same even pair
    have nonnegative (x : Fin X.n) : 0 ≤ H x % 3 := Int.emod_nonneg _ (by decide)
    have within (x : Fin X.n) : (H x % 3).toNat < 3 := by
      have bound := Int.emod_lt_of_pos (H x) (by decide : (0:Int)<3)
      omega
    let f (x : Fin X.n) : Fin 3 := ⟨(H x % 3).toNat,within x⟩
    have tip0 (i : X.P) : f (X.tip i) = 0 := by
      apply Fin.ext
      change (H (X.tip i)%3).toNat=0
      have x : H (X.tip i)=6*X.lev i (a i) := hpin (some i)
      rw [x]
      omega
    refine ⟨fun i => (base i).1,H,f,fun _ => 1,hpin none,?_,hedge,fun i => hpin (some i),?_⟩
    · intro x
      change H x%3=(((H x%3).toNat : Nat) : Int)
      omega
    · intro e
      rw [tip0,tip0]
      exact ⟨(by change (1 : Fin 3) ≠ 0; decide),(by change (1 : Fin 3) ≠ 0; decide),
        (h (X.u e) (X.v e)).2.2.2.2.1 e rfl rfl⟩
  · rintro ⟨aa,H,f,mid,hroot,mod3,edges,pins,menu⟩ i j
    have unary (k : X.P) : X.unary A k (a k) := by
      refine ⟨aa k,?_⟩
      have h := distBound connected H edges X.root (X.tip k)
      simpa [hroot,pins] using h
    refine ⟨unary i,unary j,fun eq => congrArg a eq,?_,?_,?_⟩
    · have h := distBound connected H edges (X.tip i) (X.tip j)
      rw [pins,pins] at h
      convert h using 1 <;> congr 1 <;> omega
    · intro e eq1 eq2
      simpa [eq1,eq2] using (menu e).2.2
    · intro e eq1 eq2
      simpa [eq1,eq2] using (menu e).2.2

private def flat {m n : Nat} (f : Fin m → Fin n → Bool) : List Bool :=
  (List.ofFn fun i => List.ofFn (f i)).flatten

private theorem flat_eq {m n : Nat} (f : Fin m → Fin n → Bool) :
    flat f = List.ofFn (fun k : Fin (m*n) => f k.divNat k.modNat) := by
  rw [List.ofFn_mul]
  unfold flat
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  congr 1
  · apply Fin.ext
    symm
    change (i.val*n+j.val)/n = i.val
    rw [Nat.mul_comm i.val, Nat.mul_add_div (by have := j.isLt; omega),Nat.div_eq_of_lt j.isLt]
    omega
  · apply Fin.ext
    symm
    change (i.val*n+j.val)%n=j.val
    rw [Nat.mul_comm i.val,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]

private theorem flat_len {m n : Nat} (f : Fin m → Fin n → Bool) : (flat f).length = m*n := by
  simp [flat_eq]

private theorem flat_index_lt {m n : Nat} (i : Fin m) (j : Fin n) : i.val*n+j.val<m*n := by
  have first : i.val*n+j.val < (i.val+1)*n := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  exact first.trans_le (Nat.mul_le_mul_right _ (by omega))

private theorem flat_value {m n : Nat} (f : Fin m → Fin n → Bool) (i : Fin m) (j : Fin n) :
    (flat f).getD (i.val*n+j.val) false = f i j := by
  have h : i.val*n+j.val<(flat f).length := by rw [flat_len]; exact flat_index_lt i j
  rw [List.getD_eq_getElem _ _ h]
  simp only [flat_eq,List.getElem_ofFn]
  congr 1
  · apply Fin.ext
    change (i.val*n+j.val)/n = i.val
    rw [Nat.mul_comm i.val, Nat.mul_add_div (by have := j.isLt; omega),Nat.div_eq_of_lt j.isLt]
    omega
  · apply Fin.ext
    change (i.val*n+j.val)%n=j.val
    rw [Nat.mul_comm i.val,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]

private def Walls.num (X : Walls) := (X.p+1)*(X.d+1)+X.q*(2*X.K+1)+2
private def Walls.aWire (X : Walls) (i : X.P) (a : X.J) := i.val*(X.d+1)+a.val
private def Walls.mWire (X : Walls) (e : X.Q) (k : X.W) :=
  (X.p+1)*(X.d+1)+(e.val*(2*X.K+1)+k.val)
private def Walls.bits (X : Walls) (A : X.P → X.J → Bool) (M : X.Q → X.W → Bool) :=
  flat A ++ flat M ++ [false,true]

private theorem Wall_len (X : Walls) (A : X.P → X.J → Bool) (M : X.Q → X.W → Bool) :
    (X.bits A M).length = X.num := by simp [Walls.bits,Walls.num,flat_len,Nat.add_assoc]

private theorem a_bound (X : Walls) (i : X.P) (a : X.J) : X.aWire i a < X.num := by
  have h := flat_index_lt i a
  change i.val*(X.d+1)+a.val < (X.p+1)*(X.d+1)+X.q*(2*X.K+1)+2
  omega

private theorem m_bound (X : Walls) (e : X.Q) (k : X.W) : X.mWire e k < X.num := by
  have h := flat_index_lt e k
  change (X.p+1)*(X.d+1)+(e.val*(2*X.K+1)+k.val) < (X.p+1)*(X.d+1)+X.q*(2*X.K+1)+2
  omega

private theorem a_value (X : Walls) (A : X.P → X.J → Bool) (M : X.Q → X.W → Bool)
    (i : X.P) (a : X.J) : read [] (X.bits A M) (X.aWire i a) = A i a := by
  change ((flat A ++ flat M) ++ [false,true]).getD (X.aWire i a) false = A i a
  have h : X.aWire i a < (flat A).length := by rw [flat_len]; exact flat_index_lt i a
  rw [List.getD_append _ _ _ _ (by simp; omega),List.getD_append _ _ _ _ h]
  exact flat_value A i a

private theorem m_value (X : Walls) (A : X.P → X.J → Bool) (M : X.Q → X.W → Bool)
    (e : X.Q) (k : X.W) : read [] (X.bits A M) (X.mWire e k) = M e k := by
  change ((flat A ++ flat M) ++ [false,true]).getD (X.mWire e k) false = M e k
  have h : e.val*(2*X.K+1)+k.val < (flat M).length := by rw [flat_len]; exact flat_index_lt e k
  have a : (flat A).length = (X.p+1)*(X.d+1) := flat_len A
  rw [List.getD_append _ _ _ _ (by simp only [List.length_append,Walls.mWire,a]; omega)]
  rw [List.getD_append_right _ _ _ _ (by rw [a]; exact Nat.le_add_right _ _)]
  simpa [Walls.mWire,a] using flat_value M e k

private noncomputable def propE (P : Prop) : BExpr := by
  classical
  exact .const (decide P)

private theorem propE_bound (P : Prop) (n : Nat) : (propE P).bounded n := by
  classical
  trivial

private theorem propE_cost (P : Prop) : (propE P).cost = 1 := by
  classical
  rfl

private theorem propE_value (P : Prop) (v : Nat → Bool) : (propE P).eval v = true ↔ P := by
  classical
  simp [propE,BExpr.eval]

private noncomputable def unaryE (X : Walls) (i : X.P) (a : X.J) : BExpr :=
  .bin true (.wire (X.aWire i a))
    (propE (|6*(X.lev i a)| ≤ (X.G.dist X.root (X.tip i) : Int)))

private noncomputable def menuE (X : Walls) (e : X.Q) (z : Int) : BExpr :=
  anyE fun k : X.W => .bin true (propE (z = (k.val : Int)-X.K)) (.wire (X.mWire e k))

private noncomputable def sideE (X : Walls) (i : X.P) (a : X.J) (j : X.P) (b : X.J) : BExpr :=
  allE fun e : X.Q =>
    if X.u e=i ∧ X.v e=j then menuE X e (X.lev j b-X.lev i a) else .const true

private noncomputable def initE (X : Walls) (x : Entry X.P X.J) : BExpr :=
  let (i,a) := x.1
  let (j,b) := x.2
  BExpr.fold true [
    unaryE X i a,
    unaryE X j b,
    propE (i=j → a=b),
    propE (|6*(X.lev i a-X.lev j b)| ≤ (X.G.dist (X.tip i) (X.tip j) : Int)),
    sideE X i a j b,
    sideE X j b i a]

private theorem side_bound (X : Walls) (i : X.P) (a : X.J) (j : X.P) (b : X.J) :
    (sideE X i a j b).bounded X.num := by
  apply allE_bound
  intro e
  split
  · apply anyE_bound
    intro k
    exact ⟨propE_bound _ _,m_bound X e k⟩
  · trivial

private theorem init_bound (X : Walls) (x : Entry X.P X.J) : (initE X x).bounded X.num := by
  obtain ⟨⟨i,a⟩,⟨j,b⟩⟩ := x
  apply fold_bound
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro e (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact ⟨a_bound X i a, propE_bound _ _⟩
  · exact ⟨a_bound X j b, propE_bound _ _⟩
  · exact propE_bound _ _
  · exact propE_bound _ _
  · exact side_bound X i a j b
  · exact side_bound X j b i a

private def initCap (q w : Nat) : Nat := 15+2*(q*(2+3*w))

private theorem side_cost (X : Walls) (i : X.P) (a : X.J) (j : X.P) (b : X.J) :
    (sideE X i a j b).cost ≤ 1+X.q*(2+3*(2*X.K+1)) := by
  have h := allE_cost
    (fun e : X.Q => if X.u e=i ∧ X.v e=j then menuE X e (X.lev j b-X.lev i a) else .const true)
    (1+(2*X.K+1)*3) (by
      intro e
      split
      · simpa [menuE] using (anyE_cost (fun k : X.W =>
            BExpr.bin true (propE (X.lev j b-X.lev i a=(k.val : Int)-X.K)) (.wire (X.mWire e k)))
            2 (by simp [BExpr.cost,propE_cost]))
      · simp [BExpr.cost])
  have eq : 1+(2*X.K+1)*3+1 = 2+3*(2*X.K+1) := by omega
  rwa [eq,Fintype.card_fin] at h

private theorem init_cost (X : Walls) (x : Entry X.P X.J) :
    (initE X x).cost ≤ initCap X.q (2*X.K+1) := by
  obtain ⟨⟨i,a⟩,⟨j,b⟩⟩ := x
  have hi := side_cost X i a j b
  have hj := side_cost X j b i a
  change (BExpr.fold true [unaryE X i a,unaryE X j b,propE _,propE _,
    sideE X i a j b,sideE X j b i a]).cost ≤ _
  simp only [BExpr.fold,BExpr.cost,unaryE,propE_cost,initCap]
  omega

private theorem side_value (X : Walls) (A : X.P → X.J → Bool) (M : X.Q → X.W → Bool)
    (i : X.P) (a : X.J) (j : X.P) (b : X.J) :
    (sideE X i a j b).eval (read [] (X.bits A M)) = true ↔
      ∀ e, X.u e=i → X.v e=j → X.menu M e (X.lev j b-X.lev i a) := by
  unfold sideE
  rw [allE_value]
  apply forall_congr'
  intro e
  by_cases h : X.u e=i ∧ X.v e=j
  · obtain ⟨h1,h2⟩ := h
    simp [h1,h2,menuE,anyE_value,BExpr.eval,propE_value,m_value,Walls.menu]
  · simp [h,BExpr.eval]
    intro h1 h2
    exact False.elim (h ⟨h1,h2⟩)

private theorem init_value (X : Walls) (A : X.P → X.J → Bool) (M : X.Q → X.W → Bool)
    (i j : X.P) (a b : X.J) :
    (initE X ((i,a),(j,b))).eval (read [] (X.bits A M)) = true ↔
      X.initial A M i a j b := by
  change (BExpr.fold true [unaryE X i a,unaryE X j b,propE _,propE _,
    sideE X i a j b,sideE X j b i a]).eval (read [] (X.bits A M)) = true ↔ _
  simp [BExpr.fold,BExpr.eval,unaryE,propE_value,a_value,side_value,Walls.initial,Walls.unary]

private theorem full_summary {I A : Type} [Fintype I] [DecidableEq I] [Nonempty A]
    (m : I → A → A → A → A) (hm : Majority m)
    (R : PairRel I A) (closed : ClosedPair m R) (symm : SymmetricPair R)
    (dg : DiagonalPair R) (path : PathPair R) (z : I) :
    ((∃ a, R z a z a) ↔ ∃ f, FullPair R f) ∧
    (∀ i a j b, R i a j b ↔ ∃ f, FullPair R f ∧ f i=a ∧ f j=b) ∧
    (∀ (S : Finset I) (a : I → A),
      (∃ f, FullPair R f ∧ ∀ i ∈ S, f i=a i) ↔ (∃ c, R z c z c) ∧ PartialPair R S a) := by
  classical
  have condition (S : Finset I) (a : I → A) :
      (∃ f, FullPair R f ∧ ∀ i ∈ S, f i=a i) ↔ (∃ c, R z c z c) ∧ PartialPair R S a := by
    constructor
    · rintro ⟨f,full,agree⟩
      refine ⟨⟨f z,full z z⟩,?_⟩
      intro i hi j hj
      rw [← agree i hi,← agree j hj]
      exact full i j
    · rintro ⟨⟨c,w⟩,localOk⟩
      exact complete m hm R closed symm dg path ⟨z,c,w⟩ S a localOk
  refine ⟨?_,?_,condition⟩
  · constructor
    · rintro ⟨c,w⟩
      have ⟨f,h,_⟩ := (condition ∅ (fun _ => c)).mpr ⟨⟨c,w⟩,by simp [PartialPair]⟩
      exact ⟨f,h⟩
    · rintro ⟨f,h⟩
      exact ⟨f z,h z z⟩
  · intro i a j b
    constructor
    · intro h
      let f (k : I) := if k=i then a else b
      have fi : f i=a := by simp [f]
      have fj : f j=b := by
        by_cases eq : j=i
        · subst j
          simpa [f] using dg i a b h
        · simp [f,eq]
      have di := firstDiagonal dg path h
      have dj := firstDiagonal dg path (symm i a j b h)
      have part : PartialPair R ({i,j} : Finset I) f := by
        intro x hx y hy
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
        rcases hx with hx|hx <;> rcases hy with hy|hy
        · simpa only [hx,hy,fi] using di
        · simpa only [hx,hy,fi,fj] using h
        · simpa only [hx,hy,fi,fj] using symm i a j b h
        · simpa only [hx,hy,fj] using dj
      obtain ⟨g,hg,agree⟩ := complete m hm R closed symm dg path ⟨i,a,di⟩ {i,j} f part
      exact ⟨g,hg,(agree i (by simp)).trans fi,(agree j (by simp)).trans fj⟩
    · rintro ⟨f,full,fi,fj⟩
      simpa only [fi,fj] using full i j

private def scale (X : Walls) : Nat := 32*(X.n+X.p+X.d+X.q+X.K+2)

private theorem total_size (X : Walls) :
    let N := Fintype.card (Entry X.P X.J)
    N*initCap X.q (2*X.K+1) + N*(N*roundCap (X.p+1) (X.d+1)) + (1+(X.d+1)) ≤ (scale X)^16 := by
  dsimp only
  let B := scale X
  have big : 16 ≤ B := by unfold B scale; omega
  have pB : X.p+1 ≤ B := by unfold B scale; omega
  have dB : X.d+1 ≤ B := by unfold B scale; omega
  have qB : X.q ≤ B := by unfold B scale; omega
  have wB : 2*X.K+1 ≤ B := by unfold B scale; omega
  have square : 16 ≤ B^2 := by
    have h := Nat.mul_le_mul big big
    rw [pow_two]
    omega
  have cardB : Fintype.card (Entry X.P X.J) ≤ B^4 := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    rw [show B^4 = (B*B)*(B*B) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul pB dB) (Nat.mul_le_mul pB dB)
  have initB : initCap X.q (2*X.K+1) ≤ B^3 := by
    unfold initCap
    calc
      _ ≤ 15+2*(B*(4*B)) := Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul qB (by omega))) _
      _ = 15+8*B^2 := by ring
      _ ≤ 9*B^2 := by omega
      _ ≤ B^3 := by
        rw [show B^3 = B * B^2 by ring]
        exact Nat.mul_le_mul_right _ (by omega)
  have roundB : roundCap (X.p+1) (X.d+1) ≤ B^3 := by
    unfold roundCap
    calc
      _ ≤ 2+B*(3*B) := Nat.add_le_add_left (Nat.mul_le_mul pB (by omega)) _
      _ = 2+3*B^2 := by ring
      _ ≤ 4*B^2 := by omega
      _ ≤ B^3 := by
        rw [show B^3 = B * B^2 by ring]
        exact Nat.mul_le_mul_right _ (by omega)
  have outB : 1+(X.d+1) ≤ B^2 := by
    calc
      _ ≤ 2*B := by omega
      _ ≤ B^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  have mono {i j : Nat} (h : i ≤ j) : B^i ≤ B^j :=
    Nat.pow_le_pow_right (by omega) h
  calc
    _ ≤ B^4 * B^3 + B^4 * (B^4 * B^3) + B^2 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul cardB initB)
        (Nat.mul_le_mul cardB (Nat.mul_le_mul cardB roundB))) outB
    _ = B^7+B^11+B^2 := by ring
    _ ≤ B^11+B^11+B^11 := Nat.add_le_add (Nat.add_le_add (mono (by decide)) le_rfl) (mono (by decide))
    _ = 3*B^11 := by ring
    _ ≤ B^12 := by
      rw [show B^12 = B * B^11 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ B^16 := mono (by decide)

private theorem wallProof (X : Walls) (connected : X.G.Connected)
    (atRoot : X.side X.root=false) (opposite : ∀ a b, X.G.Adj a b → X.side a ≠ X.side b)
    (atTips : ∀ i, X.side (X.tip i)=false) :
    ∃ (C : Circuit) (tap : X.P → X.J → X.P → X.J → Nat),
      Monotone2 C ∧ ReadsBack X.num C ∧ C.size ≤ (scale X)^16 ∧ C.output < X.num+C.size ∧
      (∀ i a j b, tap i a j b < X.num+C.size) ∧
      ∀ (A : X.P → X.J → Bool) (M : X.Q → X.W → Bool),
        (∃ m : X.P → X.J → X.J → X.J → X.J,
          Majority m ∧ ClosedPair m (X.initial A M)) →
        let val := fun k => (C.wires (X.bits A M)).getD k false = true
        (val C.output ↔ ∃ h, X.good A M h) ∧
        (∀ i a j b, val (tap i a j b) ↔ ∃ h, X.good A M h ∧ h i=a ∧ h j=b) ∧
        (∀ (S : Finset X.P) (a : X.P → X.J),
          (∃ h, X.good A M h ∧ ∀ i ∈ S, h i=a i) ↔
            val C.output ∧ ∀ i ∈ S, ∀ j ∈ S, val (tap i (a i) j (a j))) := by
  classical
  let E := Entry X.P X.J
  let N := Fintype.card E
  let n := X.num
  let z : X.P := 0
  let r (bits : List Bool) : PairRel X.P X.J :=
    fun i a j b => (initE X ((i,a),(j,b))).eval (read [] bits) = true
  obtain ⟨p,stage,_,lp,sp,bp,ep⟩ := compileFamilyOn (Finset.univ : Finset E) n [] (legal_empty n)
    (initE X) (initCap X.q (2*X.K+1))
    (fun x _ => by simpa [n] using init_bound X x) (fun x _ => init_cost X x)
  have start (bits : List Bool) (len : bits.length=n) (i : X.P) (a : X.J) (j : X.P) (b : X.J) :
      read p bits (stage ((i,a),(j,b))) = true ↔ r bits i a j b := by
    rw [ep bits len _ (by simp)]
  obtain ⟨q,tap,pq,lq,sq,bq,eq⟩ := compileRounds n p lp stage (fun x => bp x (by simp)) r start N
  let finalE := anyE fun a : X.J => BExpr.wire (tap ((z,a),(z,a)))
  obtain ⟨last,out,ql,ll,sl,bo,eo⟩ := compile n q lq finalE (anyE_bound _ _ (fun _ => bq _))
  have sb : last.length ≤ (scale X)^16 := by
    have lastCost : finalE.cost ≤ 1+(X.d+1) := by
      simpa [finalE] using (anyE_cost (fun a : X.J => BExpr.wire (tap ((z,a),(z,a)))) 0
        (fun _ => by rfl))
    simp only [Finset.card_univ,List.length_nil,Nat.zero_add] at sp
    have cap := total_size X
    simp only [Fintype.card_fin] at sq
    change q.length ≤ p.length + N*(N*roundCap (X.p+1) (X.d+1)) at sq
    change p.length ≤ N*initCap X.q (2*X.K+1) at sp
    change N*initCap X.q (2*X.K+1) + N*(N*roundCap (X.p+1) (X.d+1)) +
      (1+(X.d+1)) ≤ _ at cap
    omega
  have boundTap : ∀ (i : X.P) (a : X.J) (j : X.P) (b : X.J),
      tap ((i,a),(j,b)) < n+last.length := by
    intro i a j b
    have := bq ((i,a),(j,b))
    have := pref_len ql
    omega
  refine ⟨⟨last,out⟩,(fun i a j b => tap ((i,a),(j,b))),ll.1,ll.2,sb,bo,boundTap,?_⟩
  intro A M maj
  obtain ⟨m,hm,closed⟩ := maj
  let bits := X.bits A M
  have len : bits.length=n := Wall_len X A M
  have init_eq : r bits = X.initial A M := by
    funext i a j b
    exact propext (init_value X A M i j a b)
  let R := iteratePairs (X.initial A M) N
  have closure (t : Nat) :
      ClosedPair m (iteratePairs (X.initial A M) t) ∧
      SymmetricPair (iteratePairs (X.initial A M) t) ∧ DiagonalPair (iteratePairs (X.initial A M) t) := by
    induction t with
    | zero => exact ⟨closed,initSymm X A M,initDiag X A M⟩
    | succ t ih => exact ⟨step_closed ih.1,step_symmetric ih.2.1,step_diagonal ih.2.2⟩
  have path : PathPair R := stabilized (X.initial A M)
  have ⟨existsOk,pairOk,partialOk⟩ :=
    full_summary m hm R (closure N).1 (closure N).2.1 (closure N).2.2 path z
  have full (f : X.P → X.J) : FullPair R f ↔ X.good A M f :=
    (stable_trace (X.initial A M) N f).trans (initial_good X connected atRoot opposite atTips A M f)
  have evalQ (i j : X.P) (a b : X.J) : read q bits (tap ((i,a),(j,b))) = true ↔ R i a j b := by
    simpa only [init_eq] using eq bits len i a j b
  have evalTap (i j : X.P) (a b : X.J) :
      read last bits (tap ((i,a),(j,b))) = true ↔ R i a j b := by
    rw [read_prefix ql bits (by simpa only [len] using bq ((i,a),(j,b)))]
    exact evalQ i j a b
  have output : read last bits out = true ↔ ∃ a, R z a z a := by
    rw [eo bits len]
    simp only [finalE,anyE_value,BExpr.eval,evalQ z z]
  change (read last bits out = true ↔ ∃ h, X.good A M h) ∧
    (∀ i a j b, read last bits (tap ((i,a),(j,b))) = true ↔ ∃ h, X.good A M h ∧ h i=a ∧ h j=b) ∧
    (∀ (S : Finset X.P) (a : X.P → X.J),
      (∃ h, X.good A M h ∧ ∀ i ∈ S, h i=a i) ↔ read last bits out = true ∧
        ∀ i ∈ S, ∀ j ∈ S, read last bits (tap ((i,a i),(j,a j))) = true)
  refine ⟨?_,?_,?_⟩
  · simpa only [output,← full] using existsOk
  · intro i a j b
    simpa only [evalTap,← full] using pairOk i a j b
  · intro S a
    simpa only [PartialPair,output,evalTap,← full] using partialOk S a

end PEqualNP.Outside.L_meta_61176

theorem PEqualNP.Outside.L_meta_61176 : (letI : ∀ X : Prop, Decidable X := Classical.propDecidable
∀ n p d q K : Nat, let P := Fin (p+1)
  let J := Fin (d+1)
  let W := Fin (2*K+1)
  ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (root : Fin n)
      (tip : P → Fin n) (u v : Fin q → P) (lev : P → J → Int),
    G.Connected → side root = false → (∀ x y, G.Adj x y → side x ≠ side y) →
    (∀ i, side (tip i) = false) →
    let inputs := (p+1)*(d+1)+q*(2*K+1)+2
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : P → J → P → J → Nat),
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
      C.size ≤ (32*(n+p+d+q+K+2))^16 ∧ C.output < inputs+C.size ∧
      (∀ i a j b, tap i a j b < inputs+C.size) ∧
      ∀ (A : P → J → Bool) (M : Fin q → W → Bool),
        let bits := (List.ofFn (fun i => List.ofFn (A i))).flatten ++
          (List.ofFn (fun e => List.ofFn (M e))).flatten ++ [false,true]
        let unary := fun i a => A i a = true ∧
          |6*(lev i a)| ≤ (G.dist root (tip i) : Int)
        let menu := fun e (z : Int) => ∃ k : W, z = (k.val : Int)-K ∧ M e k = true
        let R := fun i j a b => unary i a ∧ unary j b ∧ (i = j → a = b) ∧
          |6*(lev i a-lev j b)| ≤ (G.dist (tip i) (tip j) : Int) ∧
          (∀ e, u e = i → v e = j → menu e (lev j b-lev i a)) ∧
          (∀ e, u e = j → v e = i → menu e (lev i a-lev j b))
        (∃ m : P → J → J → J → J,
          (∀ i a b, m i a a b = a ∧ m i a b a = a ∧ m i b a a = a) ∧
          ∀ i j a b c x y z, R i j a x → R i j b y → R i j c z →
            R i j (m i a b c) (m j x y z)) →
        let good := fun (a : P → J) => (∀ i, A i (a i) = true) ∧
          ∃ (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
            H root = 0 ∧ (∀ x, H x % 3 = ((f x).val : Int)) ∧
            (∀ x y, G.Adj x y → |H x-H y|=1) ∧ (∀ i, H (tip i)=6*lev i (a i)) ∧
            ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧
              menu e (lev (v e) (a (v e))-lev (u e) (a (u e)))
        let val := fun k => (C.wires bits).getD k false = true
        (val C.output ↔ ∃ h, good h) ∧
        (∀ i a j b, val (tap i a j b) ↔ ∃ h, good h ∧ h i = a ∧ h j = b) ∧
        (∀ (S : Finset P) (a : P → J),
          (∃ h, good h ∧ ∀ i ∈ S, h i = a i) ↔
            val C.output ∧ ∀ i ∈ S, ∀ j ∈ S, val (tap i (a i) j (a j)))) := by
  classical
  dsimp only
  intro n p d q K
  intro G side root tip u v lev connected atRoot opposite atTips
  exact PEqualNP.Outside.L_meta_61176.wallProof
    ⟨n,p,d,q,K,G,side,root,tip,u,v,lev⟩ connected atRoot opposite atTips
