import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra

/-! Common return in a chain of bounded tests. The proof does not
require symmetry of the ternary relation. -/
namespace Codegree150
open Finset
variable {V : Type*} {q D m L : ℕ}
abbrev Triple (V : Type*) := V → V → V → Prop
abbrev Region (V : Type*) := V → Prop

def large (m : ℕ) (W : Region V) : Prop :=
  ∃ S : Finset V, m ≤ S.card ∧ ∀ x ∈ S, W x

lemma large.mono {U W : Region V} (h : large m U)
    (step : ∀ x, U x → W x) : large m W := by
  obtain ⟨S, hs, hh⟩ := h
  exact ⟨S, hs, fun x hx => step x (hh x hx)⟩

lemma large.pair {W : Region V} (h : large m W) (hm : 2 ≤ m) :
    ∃ x y, x ≠ y ∧ W x ∧ W y := by
  obtain ⟨S, hs, hh⟩ := h
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (le_trans hm hs)
  exact ⟨x, y, hxy, hh _ hx, hh _ hy⟩

def reach (E : Triple V) (X : Region V) : ℕ → Region V
  | 0 => X
  | t+1 => fun z => ∃ x y, x ≠ y ∧ reach E X t x ∧ reach E X t y ∧ E x y z

structure Levels (E : Triple V) (A : ℕ → Region V) (q m D : ℕ) : Prop where
  nest : ∀ ⦃i j⦄, i ≤ j → j ≤ D → ∀ x, A i x → A j x
  common : ∀ h, h < D → ∀ f : Fin q → V × V,
    (∀ i, (f i).1 ≠ (f i).2 ∧ A h (f i).1 ∧ A h (f i).2) →
      ∃ i j, i < j ∧ large m (fun z =>
        A (h+1) z ∧ E (f i).1 (f i).2 z ∧ E (f j).1 (f j).2 z)

variable {E : Triple V} {A : ℕ → Region V} {X : Region V}
  {h : ℕ} {J : ℕ → Prop}

def shared (E : Triple V) (A : ℕ → Region V) (X : Region V)
    (m h : ℕ) (J : ℕ → Prop) : Prop :=
  large m (fun z => A h z ∧ ∀ t, J t → reach E X t z)

def shift (J : ℕ → Prop) (s : ℕ) : ℕ → Prop := fun u => ∃ t, J t ∧ u = t+s

lemma Levels.advance (T : Levels E A q m D) (hm : 2 ≤ m)
    (base : shared E A X m h J) (hh : h < D) :
    shared E A X m (h+1) (shift J 1) := by
  obtain ⟨x,y,hxy,⟨hx,px⟩,hy,py⟩ := large.pair base hm
  obtain ⟨_,_,_,B⟩ := T.common h hh (fun _ => (x,y)) (fun _ => ⟨hxy,hx,hy⟩)
  apply large.mono B
  rintro z ⟨hz,hz',_⟩
  refine ⟨hz, ?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨x,y,hxy,px t ht,py t ht,hz'⟩

lemma Levels.path (T : Levels E A q m D) (hm : 2 ≤ m)
    (base : shared E A X m h J) (n : ℕ) (hh : h+n ≤ D) :
    shared E A X m (h+n) (shift J n) := by
  induction n with
  | zero =>
    apply large.mono base
    rintro z ⟨hz,ht⟩
    refine ⟨hz, ?_⟩
    rintro u ⟨t,hj,he⟩
    rw [he]
    exact ht t hj
  | succ n ih =>
    apply large.mono (T.advance hm (ih (by omega)) (by omega))
    rintro z ⟨hz,ht⟩
    refine ⟨hz, ?_⟩
    rintro _ ⟨t,hj,rfl⟩
    exact ht _ ⟨t+n,⟨t,hj,rfl⟩,rfl⟩

lemma Levels.fork (T : Levels E A q m D) (hq : 3 ≤ q) (hm : 2 ≤ m)
    (base : shared E A X m h J) (hh : h+q ≤ D) :
    ∃ i s : ℕ, 1 ≤ i ∧ 1 ≤ s ∧ i+s ≤ q ∧
      shared E A X m (h+q) (fun t => shift J i t ∨ shift J (i+s) t) := by
  have ex : ∀ i : Fin q, ∃ a : V × V,
      (a.1 ≠ a.2 ∧ A (h+(q-1)) a.1 ∧ A (h+(q-1)) a.2) ∧
      (∀ t, J t → reach E X (t+i.val) a.1 ∧ reach E X (t+i.val) a.2) := by
    intro i
    obtain ⟨x,y,hxy,⟨hx,px⟩,hy,py⟩ := large.pair (T.path hm base i.val (by omega)) hm
    exact ⟨(x,y),⟨hxy,T.nest (by omega) (by omega) _ hx,T.nest (by omega) (by omega) _ hy⟩,
      fun t hj => ⟨px _ ⟨t,hj,rfl⟩,py _ ⟨t,hj,rfl⟩⟩⟩
  choose f hf using ex
  obtain ⟨i,j,hij,B⟩ := T.common (h+(q-1)) (by omega) f (fun i => (hf i).1)
  refine ⟨i.val+1,j.val-i.val,by omega,by omega,by omega,large.mono B ?_⟩
  rintro z ⟨hz,hi,hj⟩
  rw [show h+(q-1)+1 = h+q by omega] at hz
  refine ⟨hz, ?_⟩
  rintro _ (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
  · exact ⟨_,_,(hf i).1.1,((hf i).2 t ht).1, ((hf i).2 t ht).2,hi⟩
  · rw [show t+(i.val+1+(j.val-i.val)) = t+j.val+1 by omega]
    exact ⟨_,_,(hf j).1.1,((hf j).2 t ht).1, ((hf j).2 t ht).2,hj⟩

/-- At a fixed difference we retain an entire arithmetic progression
from the least time. The various differences can use the same block. -/
def times (q u : ℕ) (c : Fin (q-1) → ℕ) : ℕ → Prop :=
  fun t => ∃ a k, k ≤ c a ∧ t = u + k * (a.val+1)

lemma Levels.rounds (T : Levels E A q m D) (hq : 3 ≤ q) (hm : 2 ≤ m)
    (start : large m (fun x => A 1 x ∧ X x)) (r : ℕ) (hD : 1+r*q ≤ D) :
    ∃ u : ℕ, u ≤ r*q ∧ ∃ c : Fin (q-1) → ℕ,
      (∑ a, c a) = r ∧ shared E A X m (1+r*q) (times q u c) := by
  induction r with
  | zero =>
    simp only [zero_mul, add_zero]
    refine ⟨0, le_rfl, fun _ => 0, by simp, large.mono start ?_⟩
    rintro z ⟨hz, hx⟩
    refine ⟨hz, ?_⟩
    rintro t ⟨a,k,hk,ht⟩
    have hk' : k = 0 := Nat.eq_zero_of_le_zero hk
    rw [ht, hk', zero_mul, add_zero]
    exact hx
  | succ r ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at hD
    obtain ⟨u,hu,c,hc,B⟩ := ih (by omega)
    obtain ⟨i,s,hi,hs,his,C⟩ := T.fork hq hm B hD
    let b : Fin (q-1) := ⟨s-1, by omega⟩
    have hb : b.val+1 = s := by dsimp [b]; omega
    rw [Nat.succ_mul, ← Nat.add_assoc]
    refine ⟨u+i, by omega, fun a => c a + if a = b then 1 else 0, ?_, large.mono C ?_⟩
    · rw [sum_add_distrib, hc]
      have he : (∑ a : Fin (q-1), if a = b then 1 else 0 : ℕ) = 1 := by
        rw [sum_eq_single b]
        · simp
        · intro a _ hne
          simp [hne]
        · simp
      rw [he]
    · rintro z ⟨hz,hz'⟩
      refine ⟨hz,?_⟩
      rintro t ⟨a,k,hk,ht⟩
      apply hz'
      change k ≤ c a + (if a = b then 1 else 0) at hk
      by_cases small : k ≤ c a
      · exact .inl ⟨u+k*(a.val+1),⟨a,k,small,rfl⟩,by omega⟩
      · have hab : a = b := by split at hk <;> first | assumption | omega
        subst a
        simp at hk
        have e : k = c b + 1 := by omega
        rw [e,Nat.succ_mul,hb] at ht
        exact .inr ⟨u+c b*(b.val+1),⟨b,c b,le_rfl,rfl⟩,by rw [hb]; omega⟩

/-- This conclusion holds for any positive common multiple L.
In particular it holds for the least common multiple. -/
theorem bounded_return (T : Levels E A q m D) (hq : 3 ≤ q) (hm : 2 ≤ m)
    (div : ∀ s : ℕ, 1 ≤ s → s < q → s ∣ L)
    (start : large m (fun x => A 1 x ∧ X x))
    (depth : 2 * ((q-1)*L*q) + 10 ≤ D) :
    let t := (q-1)*L*q+4
    large m (fun z => reach E X t z ∧ reach E X (t+L) z) := by
  let R := (q-1)*L
  change 2*(R*q)+10 ≤ D at depth
  obtain ⟨u,hu,c,hc,B⟩ := T.rounds hq hm start R (by omega)
  have ex : ∃ a : Fin (q-1), L ≤ c a := by
    by_contra! he
    have hn : (Finset.univ : Finset (Fin (q-1))).Nonempty :=
      ⟨⟨0,by omega⟩,mem_univ _⟩
    have bad := sum_lt_sum_of_nonempty (f := c) (g := fun _ => L) hn (fun i _ => he i)
    rw [hc,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at bad
    exact (lt_irrefl R) bad
  obtain ⟨a,ha⟩ := ex
  let s := a.val+1
  have dvd : s ∣ L := div s (by omega) (by dsimp [s];omega)
  have left : times q u c u := ⟨a,0,Nat.zero_le _,by simp⟩
  have right : times q u c (u+L) := by
    refine ⟨a,L/s,le_trans (Nat.div_le_self _ _) ha,?_⟩
    exact congrArg (u+·) (by rw [Nat.mul_comm]; exact (Nat.mul_div_cancel' dvd).symm)
  let t := R*q+4
  apply large.mono (T.path hm B (t-u) (by dsimp [t];omega))
  rintro z ⟨_,hz⟩
  change reach E X t z ∧ reach E X (t+L) z
  have ht : u ≤ t := by dsimp [t]; omega
  exact ⟨hz t ⟨u,left,by omega⟩,hz (t+L) ⟨u+L,right,by omega⟩⟩

/-- A finite substitute for the fixed-excess hypothesis. Remove the
other neighborhoods from each member to obtain disjoint private parts. -/
lemma excess_overlap [Fintype V] [DecidableEq V] (hq : 3 ≤ q)
    (f : Fin q → Finset V)
    (bound : ∀ i, Fintype.card V + q*q < q*(f i).card) :
    ∃ i j, i < j ∧ 2 ≤ ((f i) ∩ (f j)).card := by
  classical
  by_contra! bad
  have overlap : ∀ i j, i ≠ j → ((f i) ∩ (f j)).card ≤ 1 := by
    intro i j hn
    rcases (show i < j ∨ j < i by omega) with h|h
    · exact Nat.le_of_lt_succ (bad i j h)
    · rw [inter_comm]
      exact Nat.le_of_lt_succ (bad j i h)
  let rest (i : Fin q) := (univ.erase i).biUnion f
  let g (i : Fin q) := f i \ rest i
  have pd : (↑(univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint g := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨j,
      mem_erase.mpr ⟨ne.symm,mem_univ _⟩, (mem_sdiff.mp hy).1⟩)
  have lbound : ∀ i, Fintype.card V < q*(g i).card := by
    intro i
    have loss : ((f i) ∩ rest i).card ≤ q := by
      dsimp [rest]
      rw [inter_biUnion]
      exact le_trans card_biUnion_le (le_trans
        (sum_le_sum (g := fun _ => 1) (fun j hj => overlap i j (mem_erase.mp hj).1.symm))
        (by simp))
    have s := card_sdiff_add_card_inter (f i) (rest i)
    have u : (f i).card ≤ (g i).card + q := by dsimp [g];omega
    have w := Nat.mul_le_mul_left q u
    rw [Nat.mul_add] at w
    have := bound i
    omega
  have hsum := sum_le_sum (s := (univ : Finset (Fin q)))
    (f := fun _ => Fintype.card V / q + 1) (g := fun i => (g i).card)
    (fun i _ => Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by
      rw [Nat.mul_comm]
      exact lbound i)))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← card_biUnion pd] at hsum
  have hbad := hsum.trans (card_le_univ _)
  rw [mul_comm] at hbad
  have := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr hbad
  omega

noncomputable def neighbors [Fintype V] (E : Triple V) (x y : V) : Finset V := by
  classical
  exact univ.filter (E x y)

lemma mem_neighbors [Fintype V] (x y z : V) :
    z ∈ neighbors E x y ↔ E x y z := by
  classical
  simp [neighbors]

theorem ordinary_return [Fintype V] (hq : 3 ≤ q)
    (div : ∀ s : ℕ, 1 ≤ s → s < q → s ∣ L)
    (start : large 2 X)
    (bound : ∀ x y, x ≠ y → Fintype.card V + q*q < q*(neighbors E x y).card) :
    let t := (q-1)*L*q+4
    large 2 (fun z => reach E X t z ∧ reach E X (t+L) z) := by
  classical
  let D := 2*((q-1)*L*q)+10
  have T : Levels E (fun _ _ => True) q 2 D := by
    refine ⟨fun _ _ _ _ _ _ => trivial, ?_⟩
    intro h _ f hf
    let g (i : Fin q) := neighbors E (f i).1 (f i).2
    obtain ⟨i,j,hij,H⟩ := excess_overlap hq g (fun i => bound _ _ (hf i).1)
    refine ⟨i,j,hij,g i ∩ g j,H,?_⟩
    intro z hz
    exact ⟨trivial,(mem_neighbors _ _ _).mp (mem_inter.mp hz).1,
      (mem_neighbors _ _ _).mp (mem_inter.mp hz).2⟩
  exact bounded_return T hq le_rfl div (start.mono (fun _ hx => ⟨trivial,hx⟩)) le_rfl

def period : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.lcm (period n) (n+1)

lemma period_multiple {s n : ℕ} (hs : 1 ≤ s) (h : s ≤ n) : s ∣ period n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [period]
    by_cases e : s = n+1
    · subst s
      exact Nat.dvd_lcm_right _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem period_least {n b : ℕ}
    (h : ∀ s, 1 ≤ s → s ≤ n → s ∣ b) : period n ∣ b := by
  induction n with
  | zero => exact one_dvd _
  | succ n ih =>
    rw [period]
    exact Nat.lcm_dvd (ih fun s hs h' => h s hs (by omega)) (h _ (by omega) le_rfl)

def lag (q : ℕ) := period (q-1)
def returnTime (q : ℕ) := (q-1)*lag q*q + 4
def depthNeeded (q : ℕ) := 2*((q-1)*lag q*q) + 10

theorem test_return_lcm (T : Levels E A q m D) (hq : 3 ≤ q) (hm : 2 ≤ m)
    (start : large m (fun x => A 1 x ∧ X x)) (depth : depthNeeded q ≤ D) :
    large m (fun z => reach E X (returnTime q) z ∧ reach E X (returnTime q + lag q) z) :=
  bounded_return T hq hm (fun _ hs h => period_multiple hs (by omega)) start depth

/-- The explicit order condition is n ξ > q. -/
theorem ordinary_return_lcm [Fintype V] (hq : 3 ≤ q) (ξ : ℝ)
    (start : large 2 X)
    (order : (q : ℝ) < ξ * Fintype.card V)
    (degree : ∀ x y, x ≠ y →
      (1 / (q:ℝ) + ξ) * Fintype.card V ≤ (neighbors E x y).card) :
    large 2 (fun z => reach E X (returnTime q) z ∧ reach E X (returnTime q + lag q) z) := by
  apply ordinary_return hq (fun _ hs h => period_multiple hs (by omega)) start
  intro x y h
  have pos : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have eq : (q:ℝ) * ((1/q + ξ) * Fintype.card V)
      = Fintype.card V + (q:ℝ) * (ξ * Fintype.card V) := by
    field_simp
    ring
  have a := mul_le_mul_of_nonneg_left (degree x y h) pos.le
  rw [eq] at a
  have b := mul_lt_mul_of_pos_left order pos
  have c := lt_of_lt_of_le (add_lt_add_left b (Fintype.card V : ℝ)) a
  exact_mod_cast c

end Codegree150

/-! Simultaneous iteration in a product of triplet systems, and
the cyclic-palette obstruction from an arbitrary common return. -/
namespace Codegree150
variable {I : Type*} [Nonempty I] {V : I → Type*}
  (E : ∀ i, Triple (V i)) (X : ∀ i, Region (V i))

def productEdge : Triple (∀ i, V i) :=
  fun x y z => ∀ i, x i ≠ y i ∧ E i (x i) (y i) (z i)

def box : Region (∀ i, V i) := fun x => ∀ i, X i (x i)

theorem box_iteration (t : ℕ) (z : ∀ i, V i) :
    reach (productEdge E) (box X) t z ↔ ∀ i, reach (E i) (X i) t (z i) := by
  induction t generalizing z with
  | zero => exact Iff.rfl
  | succ t ih =>
    constructor
    · rintro ⟨x,y,_,hx,hy,h⟩ i
      exact ⟨x i,y i,(h i).1,(ih x).mp hx i,(ih y).mp hy i,(h i).2⟩
    · intro hz
      simp only [reach] at hz
      choose x y h using hz
      have xy : x ≠ y := by
        obtain ⟨i⟩ := (inferInstance : Nonempty I)
        exact fun e => (h i).1 (congrFun e i)
      exact ⟨x,y,xy,(ih x).mpr (fun i => (h i).2.1),
        (ih y).mpr (fun i => (h i).2.2.1),fun i => ⟨(h i).1,(h i).2.2.2⟩⟩

theorem cyclic_obstruction {q t L : ℕ}
    (returns : ∀ i, ∃ z, reach (E i) (X i) t z ∧ reach (E i) (X i) (t+L) z)
    (nd : ¬q ∣ L)
    (c : (∀ i, V i) → ℕ) (a : ℕ)
    (start : ∀ x, box X x → c x = a % q)
    (step : ∀ x y z, productEdge E x y z → c x = c y → c z = (c x + 1) % q) :
    False := by
  choose z hz using returns
  have label : ∀ n x, reach (productEdge E) (box X) n x → c x = (a+n)%q := by
    intro n
    induction n with
    | zero => exact start
    | succ n ih =>
      rintro w ⟨x,y,_,hx,hy,h⟩
      rw [step x y w h ((ih x hx).trans (ih y hy).symm),ih x hx,Nat.mod_add_mod,Nat.add_assoc]
  have l := label t z ((box_iteration E X _ _).mpr fun i => (hz i).1)
  have r := label (t+L) z ((box_iteration E X _ _).mpr fun i => (hz i).2)
  rw [← Nat.add_assoc] at r
  have isdiv : q ∣ L := by
    have e1 := Nat.mod_add_div (a+t) q
    have e2 := Nat.mod_add_div (a+t+L) q
    refine ⟨(a+t+L)/q-(a+t)/q,?_⟩
    rw [Nat.mul_sub]
    omega
  exact nd isdiv

theorem test_product_obstruction {q m D : ℕ} (A : ∀ i, ℕ → Region (V i))
    (T : ∀ i, Levels (E i) (A i) q m D)
    (hq : 3 ≤ q) (hm : 2 ≤ m) (hd : depthNeeded q ≤ D) (nd : ¬q ∣ lag q)
    (within : ∀ i, large m (fun x => A i 1 x ∧ X i x))
    (c : (∀ i, V i) → ℕ) (a : ℕ)
    (start : ∀ x, box X x → c x = a % q)
    (step : ∀ x y z, productEdge E x y z → c x = c y → c z = (c x + 1) % q) :
    False := by
  apply cyclic_obstruction E X (t:=returnTime q) _ nd c a start step
  intro i
  obtain ⟨x,_,_,hx,_⟩ := large.pair (test_return_lcm (T i) hq hm (within i) hd) hm
  exact ⟨x,hx⟩

/-- The initial palette rule alone is already impossible on such a
product. The injections express the presence of q+1 initial vertices
in each factor, with no distinctness condition across factors. -/
theorem ordinary_palette_exclusion {q m D : ℕ} (A : ∀ i, ℕ → Region (V i))
    (T : ∀ i, Levels (E i) (A i) q m D)
    (hq : 3 ≤ q) (hm : 2 ≤ m) (hd : depthNeeded q ≤ D) (nd : ¬q ∣ lag q)
    (f : ∀ i, Fin (q+1) → V i) (inj : ∀ i, Function.Injective (f i))
    (initial : ∀ i j, A i 0 (f i j)) :
    ¬ ∃ c : (∀ i, V i) → Fin q, ∀ x y z, productEdge E x y z →
      c x = c y → (c z).val = ((c x).val+1)%q := by
  rintro ⟨c,rule⟩
  let g (j : Fin (q+1)) (i : I) := f i j
  have dup : ∃ j k, j ≠ k ∧ c (g j) = c (g k) := by
    by_contra! h
    have bad := Fintype.card_le_of_injective (fun j => c (g j)) (by
      intro j k e
      by_contra ne
      exact h j k ne e)
    simp at bad
  obtain ⟨j,k,ne,col⟩ := dup
  have pair : ∀ i, g j i ≠ g k i := fun i eq => ne (inj i eq)
  let B (i : I) : Region (V i) := E i (g j i) (g k i)
  have within : ∀ i, large m (fun x => A i 1 x ∧ B i x) := by
    intro i
    have dp : 0 < D := by unfold depthNeeded at hd; omega
    obtain ⟨_,_,_,block⟩ := (T i).common 0 dp (fun _ => (g j i,g k i))
      (fun _ => ⟨pair i,initial i j,initial i k⟩)
    exact block.mono (fun _ h => ⟨h.1,h.2.1⟩)
  apply test_product_obstruction E B A T hq hm hd nd within
    (fun x => (c x).val) ((c (g j)).val+1)
  · exact fun x hx => rule _ _ _ (fun i => ⟨pair i,hx i⟩) col
  · exact fun x y z h e => rule x y z h (Fin.ext e)

end Codegree150

/-! Rigidity of the quotient obtained by removing the coordinates
that have an idempotent class. The proof uses no enumeration oracle. -/
namespace Codegree150
open Finset

variable {V : Type*} [Fintype V] {op : V → V → V}

/-- The quotient classes have a total symmetric completion operation.
There are no fixed points along the diagonal. -/
structure QuotientRules (op : V → V → V) : Prop where
  small : Fintype.card V ≤ 4
  symm : ∀ x y, op x y = op y x
  invol : ∀ x y, op x (op x y) = y
  move : ∀ x, op x x ≠ x

def nextClass (op : V → V → V) (x : V) := op x x

lemma QuotientRules.four (R : QuotientRules op)
    (x y z w a : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z)
    (ax : a ≠ x) (ay : a ≠ y) (az : a ≠ z) : a = w := by
  classical
  by_contra aw
  have h : ({a,w,x,y,z} : Finset V).card = 5 := by
    simp [ax,ay,az,aw,wx,wy,wz,hxy,hxz,hyz]
  have i := (card_le_univ ({a,w,x,y,z} : Finset V)).trans R.small
  omega

lemma QuotientRules.no_two (R : QuotientRules op) (x : V) :
    nextClass op (nextClass op x) ≠ x := by
  intro e
  let y := nextClass op x
  have d : op x x = y := rfl
  have a : op y y = x := e
  have b := R.invol x x
  have c := R.invol y y
  rw [d,R.symm] at b
  rw [a,b] at c
  exact R.move x c.symm

lemma QuotientRules.inject (R : QuotientRules op) (x : V) :
    Function.Injective (op x) :=
  fun _ _ e => by simpa only [R.invol] using congrArg (op x) e

lemma QuotientRules.no_third (R : QuotientRules op)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : op x y = z) : False := by
  have xz : op x z = y := by rw [← h,R.invol]
  have yz : op y z = x := by rw [← h,R.symm x y,R.invol]
  let w := nextClass op x
  have wx : w ≠ x := R.move x
  have wy : w ≠ y := fun i => hxz (R.inject x (i.trans xz.symm))
  have wz : w ≠ z := fun i => hxy (R.inject x (i.trans h.symm))
  have yy : nextClass op y = w := R.four x y z w _ hxy hxz hyz wx wy wz
    (fun i => hyz (R.inject y (i.trans yz.symm))) (R.move y)
    (fun i => hxy.symm (R.inject y (i.trans ((R.symm y x).trans h).symm)))
  have zz : nextClass op z = w := R.four x y z w _ hxy hxz hyz wx wy wz
    (fun i => hyz.symm (R.inject z (i.trans ((R.symm z y).trans yz).symm)))
    (fun i => hxz.symm (R.inject z (i.trans ((R.symm z x).trans xz).symm))) (R.move z)
  have sx : nextClass op w ≠ x := R.no_two x
  have sy : nextClass op w ≠ y := by rw [← yy]; exact R.no_two y
  have sz : nextClass op w ≠ z := by rw [← zz]; exact R.no_two z
  exact R.move w (R.four x y z w _ hxy hxz hyz wx wy wz sx sy sz)

theorem QuotientRules.linked (R : QuotientRules op) {x y : V} (hxy : x ≠ y) :
    nextClass op x = y ∨ nextClass op y = x := by
  by_cases hx : x = op x y
  · left
    exact (congrArg (op x) hx).trans (R.invol x y)
  by_cases hy : y = op x y
  · right
    exact (congrArg (op y) (hy.trans (R.symm x y))).trans (R.invol y x)
  exact False.elim (R.no_third hxy hx hy rfl)

def phaseWord (a b c : V) (i : Fin 3) : V :=
  if i = 0 then a else if i = 1 then b else c

lemma fin_three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

/-- The only nonempty quotient is the directed three-cycle, and the
original completion rule is exactly the phase equation in both
directions. The initial class may be chosen freely. -/
theorem QuotientRules.phase_classification (R : QuotientRules op) (x : V) :
    ∃ e : Fin 3 → V, Function.Bijective e ∧ e 0 = x ∧
      ∀ i j k : Fin 3, op (e i) (e j) = e k ↔ (i.val+j.val+k.val)%3 = 1 := by
  let y := nextClass op x
  let z := nextClass op y
  have yx : y ≠ x := R.move x
  have zy : z ≠ y := R.move y
  have zx : z ≠ x := R.no_two x
  have xx : op x x = y := rfl
  have yy : op y y = z := rfl
  have zz : op z z = x := (R.linked zx).resolve_right (by
    change y ≠ z
    exact zy.symm)
  have xy : op x y = x := by rw [← xx,R.invol]
  have yz : op y z = y := by rw [← yy,R.invol]
  have zx' : op z x = z := by rw [← zz,R.invol]
  have yx' : op y x = x := (R.symm _ _).trans xy
  have zy' : op z y = y := (R.symm _ _).trans yz
  have xz : op x z = z := (R.symm _ _).trans zx'
  have all : ∀ a, a = x ∨ a = y ∨ a = z := by
    intro a
    by_contra! h
    have ax := (R.linked h.1).resolve_right h.2.1.symm
    have ay := (R.linked h.2.1).resolve_right h.2.2.symm
    exact yx (ay.symm.trans ax)
  refine ⟨phaseWord x y z,⟨?_,?_⟩,rfl,?_⟩
  · intro i j
    rcases fin_three i with rfl|rfl|rfl <;> rcases fin_three j with rfl|rfl|rfl <;>
      simp [phaseWord,yx,zy,zx,yx.symm,zy.symm,zx.symm]
  · intro a
    rcases all a with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · intro i j k
    rcases fin_three i with rfl|rfl|rfl <;> rcases fin_three j with rfl|rfl|rfl <;>
      rcases fin_three k with rfl|rfl|rfl <;>
      simp [phaseWord,xx,yy,zz,xy,yz,zx',yx',zy',xz,yx,zy,zx,yx.symm,zy.symm,zx.symm]

/-- One coordinate versus the product of all others. Closure is
written for ordered triples, so that no uniform canonical order of
the coordinates or of the vertices of an edge is needed. -/
structure Sections (V W : Type*) where
  E : V → V → V → Prop
  H : W → W → W → Prop
  P : V → W → Prop
  b : V → W → Fin 3
  Esym : ∀ x y z, E x y z → E z y x
  Hsym : ∀ t s r, H t s r → H r s t
  fresh : ∀ z t, P z t → ∀ y, y ≠ z → ∃ s r, P y s ∧ H t s r
  closed : ∀ x t y s z r, P x t → P y s → E x y z → H t s r →
    P z r ∧ ((b x t).val+(b y s).val+(b z r).val)%3 = 1

namespace Sections
variable {U W : Type*} (S : Sections U W)

def same (x x' : U) : Prop :=
  ∀ t, (S.P x t ↔ S.P x' t) ∧ (S.P x t → S.b x t = S.b x' t)

lemma same_symm {x x' : U} (h : S.same x x') : S.same x' x := by
  intro t
  exact ⟨(h t).1.symm,fun a => ((h t).2 ((h t).1.mpr a)).symm⟩

lemma replace_one {x x' y z z' : U} (h : S.same x x')
    (hy : y ≠ z) (e : S.E x y z) (e' : S.E x' y z') (t : W) (p : S.P z t) :
    S.P z' t ∧ S.b z t = S.b z' t := by
  obtain ⟨s,r,py,edge⟩ := S.fresh z t p y hy
  obtain ⟨px,u⟩ := S.closed z t y s x r p py (S.Esym _ _ _ e) edge
  obtain ⟨pz,v⟩ := S.closed x' r y s z' t ((h r).1.mp px) py e' (S.Hsym _ _ _ edge)
  rw [← (h r).2 px] at v
  exact ⟨pz,by omega⟩

/-- The one-coordinate congruence used in the aligned-factor removal. -/
theorem congruence {x x' y z z' : U} (h : S.same x x')
    (hy : y ≠ z) (hy' : y ≠ z') (e : S.E x y z) (e' : S.E x' y z') :
    S.same z z' := by
  intro t
  exact ⟨⟨fun a => (S.replace_one h hy e e' t a).1,
    fun a => (S.replace_one (S.same_symm h) hy' e' e t a).1⟩,
    fun a => (S.replace_one h hy e e' t a).2⟩

end Sections

end Codegree150

/-! The final cyclic count for higher uniformities. -/
namespace Codegree150
open Finset

def previous {r : ℕ} (i : Fin r) : Fin r :=
  if h : i.val = 0 then ⟨r-1, by omega⟩ else ⟨i.val-1,by omega⟩

theorem cyclic_multiplicity {r : ℕ} (n : Fin r → ℕ)
    (pos : 0 < ∑ i, n i) (cap : (∑ i, n i) ≤ r)
    (maximal : (∑ i, max (n i) (n (previous i))) ≤ ∑ i, n i) :
    (∑ i, n i) = r ∧ ∀ i, n i = 1 := by
  have rpos : 0 < r := by omega
  have mono : ∀ i, n (previous i) ≤ n i := by
    intro i
    by_contra! hi
    have h := sum_lt_sum (s := univ) (f := n)
      (g := fun j => max (n j) (n (previous j)))
      (fun j _ => le_max_left _ _)
      ⟨i,mem_univ _,lt_of_lt_of_le hi (le_max_right _ _)⟩
    exact (not_lt_of_ge maximal) h
  have inc : ∀ a b : ℕ, ∀ ha : a < r, ∀ hb : b < r, a ≤ b →
      n ⟨a,ha⟩ ≤ n ⟨b,hb⟩ := by
    intro a b ha hb e
    induction b with
    | zero =>
      have h : a = 0 := by omega
      subst a
      exact le_rfl
    | succ b ih =>
      by_cases h : a = b+1
      · subst a
        exact le_rfl
      have he := ih (by omega) (by omega)
      apply le_trans he
      have d : previous (⟨b+1,hb⟩ : Fin r) = ⟨b,by omega⟩ := by
        simp [previous]
      exact d ▸ mono ⟨b+1,hb⟩
  let z : Fin r := ⟨0,rpos⟩
  have wrap : n ⟨r-1,by omega⟩ ≤ n z := by
    simpa [z,previous] using mono z
  have constant : ∀ i, n i = n z := fun i =>
    le_antisymm ((inc i.val (r-1) i.isLt (by omega) (by omega)).trans wrap)
      (inc 0 i.val rpos i.isLt (Nat.zero_le _))
  have total : (∑ i, n i) = r * n z := by
    rw [sum_congr rfl (fun i _ => constant i),sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have one : n z = 1 := by
    by_contra bad
    by_cases h : n z = 0
    · rw [total,h,mul_zero] at pos
      omega
    have hh := Nat.mul_le_mul_left r (show 2 ≤ n z by omega)
    omega
  exact ⟨by rw [total,one,mul_one],fun i => (constant i).trans one⟩

end Codegree150

/-! Induction on unreduced numerators. The combinatorial transfer and
extraction theorems are explicit premises of the final statement. -/

namespace Codegree150

def frac (p s : ℕ) : ℚ := (p : ℚ) / s
def trans (r : ℕ) (x : ℚ) : ℚ := 1 / ((r:ℚ)+1 - r*x)

theorem inverse_interval {p s : ℕ} (hp : 0 < p) (hs : p < s) :
    ∃ r : ℕ, 1 ≤ r ∧ r*p < s ∧ s ≤ (r+1)*p := by
  let r := (s-1)/p
  have lo : 1 ≤ r := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have lr : r*p ≤ s-1 := Nat.div_mul_le_self _ _
  have hi : s-1 < (r+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (by exact Nat.lt_succ_self r)
  exact ⟨r,lo,by omega,by omega⟩

theorem inverse_data {p s r : ℕ} (hp : 0 < p) (hr : 1 ≤ r)
    (lo : r*p < s) (hi : s ≤ (r+1)*p) :
    ∃ a : ℕ, a < p ∧ a < r*p ∧
      (0 ≤ frac a (r*p) ∧ frac a (r*p) < 1/(r:ℚ)) ∧
      trans r (frac a (r*p)) = frac p s ∧
      1 / ((r:ℚ)+1 - frac a p) = frac p s := by
  let a := (r+1)*p - s
  have ha : a + s = (r+1)*p := Nat.sub_add_cancel hi
  have ap : a < p := by rw [Nat.succ_mul] at ha; omega
  have ar : a < r*p := lt_of_lt_of_le ap (Nat.le_mul_of_pos_left p hr)
  have e : (a:ℚ) + s = (r+1:ℚ)*p := by exact_mod_cast ha
  have rp : (0:ℚ) < r := by exact_mod_cast hr
  have pp : (0:ℚ) < p := by exact_mod_cast hp
  have sp : (0:ℚ) < s := by exact_mod_cast (show 0 < s by omega)
  have eq : (r:ℚ)+1 - frac a p = (s:ℚ)/p := by
    unfold frac
    field_simp
    linarith
  have eq' : (r:ℚ)*frac a (r*p) = frac a p := by
    unfold frac
    push_cast
    field_simp
    ring
  have answer : 1 / ((r:ℚ)+1 - frac a p) = frac p s := by
    rw [eq]
    unfold frac
    field_simp
  refine ⟨a,ap,ar,⟨by unfold frac; positivity,?_⟩,?_,answer⟩
  · rw [lt_div_iff₀ rp,mul_comm,eq']
    unfold frac
    exact (div_lt_one pp).mpr (by exact_mod_cast ap)
  · unfold trans
    rw [eq']
    exact answer

def Full (G : ℚ → Prop) := ∀ y : ℚ, 0 ≤ y → y < 1 → G y

lemma all_fracs {G : ℚ → Prop} (h : ∀ p s : ℕ, p < s → G (frac p s)) : Full G := by
  intro y h0 h1
  let p := y.num.toNat
  have eqp : (p : ℚ) = (y.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr h0)
  have eq : frac p y.den = y := by rw [frac,eqp,Rat.num_div_den]
  have b : p < y.den := by
    rw [← eq] at h1
    unfold frac at h1
    have pos : (0:ℚ) < y.den := by exact_mod_cast Rat.den_pos y
    exact_mod_cast (div_lt_one pos).mp h1
  exact eq ▸ h p y.den b

def Closing (G : ℚ → Prop) :=
  ∀ x : ℚ, 0 ≤ x → x < 1 → G x → G (trans 1 x)

theorem upper_induction {G : ℚ → Prop} (zero : G 0) (close : Closing G)
    (low : ∀ p s : ℕ, 0 < p → 2*p < s → G (frac p s)) : Full G := by
  apply all_fracs
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro s hs
    by_cases hp : p = 0
    · simpa [frac,hp] using zero
    by_cases b : 2*p < s
    · exact low p s (by omega) b
    obtain ⟨a,ap,ar,⟨x0,x1⟩,eq,_⟩ := inverse_data (p:=p) (s:=s) (r:=1)
      (by omega) le_rfl (by omega) (by omega)
    rw [← eq]
    exact close _ x0 (by simpa using x1) (ih a ap _ ar)

theorem higher_induction {G : ℚ → Prop} (zero : G 0)
    (step : ∀ r : ℕ, 1 ≤ r → ∀ x : ℚ, 0 ≤ x → x < 1/(r:ℚ) → G x → G (trans r x)) :
    Full G := by
  apply all_fracs
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro s hs
    by_cases hp : p = 0
    · simpa [frac,hp] using zero
    obtain ⟨r,hr,lo,hi⟩ := inverse_interval (by omega : 0 < p) hs
    obtain ⟨a,ap,ar,⟨x0,x1⟩,eq,_⟩ := inverse_data (by omega : 0 < p) hr lo hi
    rw [← eq]
    exact step r hr _ x0 x1 (ih a ap _ ar)

theorem four_induction {G : ℚ → Prop} (zero : G 0) (close : Closing G)
    (low : ∀ r P Q : ℕ, 2 ≤ r → P < Q → G (1 / ((r:ℚ)+1 - frac P Q))) : Full G := by
  apply upper_induction zero close
  intro p s hp hs
  obtain ⟨r,hr,lo,hi⟩ := inverse_interval hp (show p < s by omega)
  obtain ⟨a,ap,_,_,_,eq⟩ := inverse_data hp hr lo hi
  have r2 : 2 ≤ r := by
    by_contra! bad
    have : r = 1 := by omega
    rw [this] at hi
    omega
  rw [← eq]
  exact low r a p r2 ap

/-- The properties used by the triple construction before extraction. -/
structure TripleRules (G B A : ℚ → Prop) : Prop where
  forget : ∀ x, A x → B x
  extract : ∀ x, B x → G x
  small : ∀ x : ℚ, 0 < x → x < 1/5 → A x
  third : B (1/3)
  fourth : A (1/4)
  fifth : A (1/5)
  step : ∀ q : ℕ, (q = 3 ∨ q = 4 ∨ q = 5) →
    ∀ x : ℚ, 0 < x → x < 1/((q:ℚ)-1) →
      B x → (4 ≤ q → A x) →
        B ((1+x)/q) ∧ (4 ≤ q → A ((1+x)/q))

def Ready (B A : ℚ → Prop) (x : ℚ) := B x ∧ (x < 1/3 → A x)

variable {G B A : ℚ → Prop}

lemma TripleRules.predecessor (H : TripleRules G B A)
    {p s q : ℕ} (hq : q = 3 ∨ q = 4 ∨ q = 5)
    (lo : (q-1)*p < s) (hi : s < q*p)
    (ih : ∀ a : ℕ, a < p → 0 < a → 2*a < s → Ready B A (frac a s)) :
    Ready B A (frac p s) := by
  let a := q*p-s
  have q3 : 3 ≤ q := by omega
  have sp : (0:ℚ) < s := by exact_mod_cast (show 0 < s by omega)
  have qp : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have a0 : 0 < a := by dsimp [a]; omega
  have eq : a+s=q*p := Nat.sub_add_cancel hi.le
  have eq' : (a:ℚ)+s=q*(p:ℚ) := by exact_mod_cast eq
  have ap : a < p := by
    rw [Nat.sub_mul,one_mul] at lo
    omega
  have b : 2*p < s := lt_of_le_of_lt (Nat.mul_le_mul_right p (by omega)) lo
  obtain ⟨hb, ha⟩ := ih a ap a0 (by omega)
  have x0 : 0 < frac a s := by unfold frac; positivity
  have x1 : frac a s < 1/((q:ℚ)-1) := by
    have prod : a*(q-1)<s := lt_of_le_of_lt (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ ap.le) lo
    have pos : (0:ℚ) < q-1 := by
      have : (3:ℚ) ≤ q := by exact_mod_cast q3
      linarith
    rw [frac,div_lt_div_iff₀ sp pos,one_mul]
    exact (show (a:ℚ)*((q:ℚ)-1) < s by
      have q1 : 1 ≤ q := by omega
      simpa only [Nat.cast_mul,Nat.cast_sub q1,Nat.cast_one] using
        (show ((a*(q-1):ℕ):ℚ) < s by exact_mod_cast prod))
  have go : (1+frac a s)/q = frac p s := by
    unfold frac
    field_simp
    linarith only [congrArg (fun u : ℚ => u * s) eq']
  have xA : 4 ≤ q → A (frac a s) := by
    intro h4
    apply ha
    apply lt_of_lt_of_le x1
    have hh : (4:ℚ) ≤ q := by exact_mod_cast h4
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨out,aligned⟩ := H.step q hq _ x0 x1 hb xA
  rw [← go]
  refine ⟨out, fun e => aligned ?_⟩
  rcases hq with e3 | e4 | e5
  · rw [e3] at e
    norm_num at e
    linarith
  · rw [e4]
  · rw [e5]
    decide

lemma reciprocal {p q s : ℕ} (hp : 0 < p) (e : s = q*p) :
    frac p s = 1 / (q:ℚ) := by
  have pp : (0:ℚ) < p := by exact_mod_cast hp
  rw [frac,e,Nat.cast_mul,mul_comm]
  exact (div_mul_eq_div_div _ _ _).trans (by rw [div_self pp.ne'])

theorem triple_induction (H : TripleRules G B A) (s p : ℕ)
    (hp : 0 < p) (hs : 2*p < s) : Ready B A (frac p s) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : 5*p < s
    · have b : frac p s < 1/5 := by
        have sp : (0:ℚ) < s := by exact_mod_cast (show 0 < s by omega)
        rw [frac,div_lt_div_iff₀ sp (by norm_num : (0:ℚ)<5),one_mul,mul_comm]
        exact_mod_cast h
      have ps : 0 < s := by omega
      have a := H.small (frac p s) (by unfold frac; positivity) b
      exact ⟨H.forget _ a,fun _ => a⟩
    by_cases e : s = 5*p
    · rw [reciprocal hp e]
      norm_num
      exact ⟨H.forget _ H.fifth, fun _ => H.fifth⟩
    by_cases l : 4*p < s
    · exact H.predecessor (q:=5) (by decide) l (by omega) ih
    by_cases f : s = 4*p
    · rw [reciprocal hp f]
      norm_num
      exact ⟨H.forget _ H.fourth,fun _ => H.fourth⟩
    by_cases r : 3*p < s
    · exact H.predecessor (q:=4) (by decide) r (by omega) ih
    by_cases d : s = 3*p
    · rw [reciprocal hp d]
      norm_num
      exact ⟨H.third,fun wrong => False.elim ((lt_irrefl _) wrong)⟩
    exact H.predecessor (q:=3) (by decide) hs (by omega) ih

/-- The rational consequence of the uniformity-dependent transfers. -/
theorem all_uniformities (Γ : ℕ → ℚ → Prop)
    (zero : ∀ k : ℕ, 3 ≤ k → Γ k 0)
    (half : ∀ k : ℕ, 3 ≤ k → Closing (Γ k))
    (high : ∀ k : ℕ, 5 ≤ k → ∀ r : ℕ, 1 ≤ r → ∀ x : ℚ,
      0 ≤ x → x < 1/(r:ℚ) → Γ k x → Γ k (trans r x))
    (four : ∀ r P Q : ℕ, 2 ≤ r → P < Q → Γ 4 (1 / ((r:ℚ)+1 - frac P Q)))
    (three : TripleRules (Γ 3) B A) (k : ℕ) (hk : 3 ≤ k)
    (y : ℚ) (hy : 0 ≤ y) (hy' : y < 1) : Γ k y := by
  rcases (show k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with rfl|rfl|large
  · exact upper_induction (zero 3 hk) (half 3 hk)
      (fun p s hp hs => three.extract _ (triple_induction three s p hp hs).1) y hy hy'
  · exact four_induction (zero 4 hk) (half 4 hk) four y hy hy'
  · exact higher_induction (zero k hk) (high k large) y hy hy'

end Codegree150

#print axioms Codegree150.large.mono
#print axioms Codegree150.large.pair
#print axioms Codegree150.Levels.advance
#print axioms Codegree150.Levels.path
#print axioms Codegree150.Levels.fork
#print axioms Codegree150.Levels.rounds
#print axioms Codegree150.bounded_return
#print axioms Codegree150.excess_overlap
#print axioms Codegree150.mem_neighbors
#print axioms Codegree150.ordinary_return
#print axioms Codegree150.period_multiple
#print axioms Codegree150.period_least
#print axioms Codegree150.test_return_lcm
#print axioms Codegree150.ordinary_return_lcm
#print axioms Codegree150.box_iteration
#print axioms Codegree150.cyclic_obstruction
#print axioms Codegree150.test_product_obstruction
#print axioms Codegree150.ordinary_palette_exclusion
#print axioms Codegree150.QuotientRules.four
#print axioms Codegree150.QuotientRules.no_two
#print axioms Codegree150.QuotientRules.inject
#print axioms Codegree150.QuotientRules.no_third
#print axioms Codegree150.QuotientRules.linked
#print axioms Codegree150.fin_three
#print axioms Codegree150.QuotientRules.phase_classification
#print axioms Codegree150.Sections.same_symm
#print axioms Codegree150.Sections.replace_one
#print axioms Codegree150.Sections.congruence
#print axioms Codegree150.cyclic_multiplicity
#print axioms Codegree150.inverse_interval
#print axioms Codegree150.inverse_data
#print axioms Codegree150.all_fracs
#print axioms Codegree150.upper_induction
#print axioms Codegree150.higher_induction
#print axioms Codegree150.four_induction
#print axioms Codegree150.TripleRules.predecessor
#print axioms Codegree150.reciprocal
#print axioms Codegree150.triple_induction
#print axioms Codegree150.all_uniformities
