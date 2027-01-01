/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 12:46:39 +08:00
-/
import integrations.gln.SphericalCongruence
import integrations.gln.DepthTwist

/-! # Proportionality of the two sums across depths

One can compare any finite list of evaluations at a time. The scalars
need not lift to a compatible system. Two evaluations suffice to check
the minors and recover a single scalar over the field.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open FunctionFieldLFunctionRoots Deformation Cv Cv.WhittakerUnfolding
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {ℓ : ℕ} [Fact ℓ.Prime] {s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)}

theorem Specialization.proportional {I : Type} {f g : I → PadicAlgCl ℓ}
    (i : ∀ x, f x ∈ s.order) (j : ∀ x, g x ∈ s.order)
    (h : ∀ (n : ℕ) (x y : I), ∃ a : seriesCut ℓ (n+1),
      s.atDepth (n+1) (f x) = a * s.atDepth (n+1) (g x) ∧
      s.atDepth (n+1) (f y) = a * s.atDepth (n+1) (g y)) :
    ∃ c : SeriesClosure ℓ, ∀ x, s.val (f x) = c * s.val (g x) := by
  have eq {a b} (ha : a ∈ s.order) (hb : b ∈ s.order)
      (e : ∀ n : ℕ, s.atDepth (n+1) a = s.atDepth (n+1) b) : s.val a = s.val b := by
    refine (s.equal_of_congruent fun n => ⟨ha,hb,?_⟩).2.2
    rw [← s.atDepth_apply _ ha,← s.atDepth_apply _ hb,e]
  have mul {a b} (ha : a ∈ s.order) (hb : b ∈ s.order) :
      s.val (a*b) = s.val a * s.val b :=
    (Specialization.relates.mul (s := s) ⟨(s.mem_order.mp ha).1,rfl⟩
      ⟨(s.mem_order.mp hb).1,rfl⟩).2
  by_cases e : ∀ y, s.val (g y) = 0
  · refine ⟨0,fun x => ?_⟩
    rw [zero_mul,← (Specialization.zero (s := s)).2]
    apply eq (i x) s.order.zero_mem
    intro n
    obtain ⟨a,u,_⟩ := h n x x
    have z : s.first ⟨g x,j x⟩ = 0 := Subtype.ext ((s.first_val _).trans (e x))
    rw [u,s.atDepth_apply _ (j x),s.atDepth_apply _ s.order.zero_mem]
    change a * seriesReduce ℓ _ (s.first ⟨g x,j x⟩) = s.reduce _ 0
    rw [z,map_zero,mul_zero,map_zero]
  push Not at e
  obtain ⟨y,hy⟩ := e
  refine ⟨s.val (f y) / s.val (g y),fun x => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hy,← mul (i x) (j y),← mul (i y) (j x)]
  apply eq (s.order.mul_mem (i x) (j y)) (s.order.mul_mem (i y) (j x))
  intro n
  obtain ⟨a,u,v⟩ := h n x y
  rw [s.atDepth_mul _ (i x) (j y),s.atDepth_mul _ (i y) (j x),u,v,mul_right_comm]

theorem Place.nonzero_lift (h : Place s) (a : SeriesClosure ℓ) :
    ∃ x, x ≠ 0 ∧ s.relates x a := by
  by_cases e : a = 0
  · subst a
    have := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod ℓ) (SeriesClosure ℓ)) ℓ
      (Fact.out : ℓ.Prime).ne_zero
    exact ⟨ℓ,Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero,by
      simpa only [CharP.cast_eq_zero (SeriesClosure ℓ) ℓ] using s.nat ℓ⟩
  obtain ⟨x,u⟩ := h.onto a
  exact ⟨x,fun z => e (u.2.symm.trans ((congrArg _ z).trans Specialization.zero.2)),u⟩

variable {k K : Type} [Field k] [Field K] [Algebra k K] {r : ℕ}
    {F : AdditiveCharacterFrame k K (PadicAlgCl ℓ)}
    {T : Finset (P k K)} {w : Sat k K (PadicAlgCl ℓ)}
    {Wh : Fam k K (r+2) → PadicAlgCl ℓ}
    {t t' : Fam k K (r+1)} {κ κ' : Fam k K (r+1) → PadicAlgCl ℓ}

structure Evaluation (T : Finset (P k K)) (r : ℕ) where
  x : P k K
  outside : x ∉ T
  ξ : Fin (r+1) → x.1
  y : Fam k K (r+1)
  adelic : IsAdelicFamily y

open Matrix

def sample (F : AdditiveCharacterFrame k K (PadicAlgCl ℓ))
    (Wh : Fam k K (r+2) → PadicAlgCl ℓ) (κ : Fam k K (r+1) → PadicAlgCl ℓ)
    (a : GL (Fin (r+2)) K) (i : Evaluation T r) :=
  WhittakerCosetSum a Wh κ (gx F i.x i.ξ) i.y

def Paired (s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)) (n : ℕ)
    (F : AdditiveCharacterFrame k K (PadicAlgCl ℓ))
    (Wh : Fam k K (r+2) → PadicAlgCl ℓ) (κ κ' : Fam k K (r+1) → PadicAlgCl ℓ)
    (i j : Evaluation T r) : Prop :=
  ∃ a : seriesCut ℓ n, ∀ z ∈ ({i,j} : Set (Evaluation T r)),
    s.atDepth n (sample F Wh κ 1 z) =
      a * s.atDepth n (sample F Wh κ' (cy (r+2) K) z)

theorem compare_integral_pairs (place : Place s) (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (hw : HasRankAndHeckeDeterminant F (r+2) w) (h : Sph F w Wh)
    (D : LaurentData s.order F w)
    (hk : Kap F t κ) (e : κ t = 1) (hk' : Kap F t' κ') (two : κ' t' ∈ s.order)
    (pairs : ∀ (n : ℕ) (i j : Evaluation T r), Paired s (n+1) F Wh κ κ' i j) :
    ∃ u, Kap F t' u ∧ Compares s F T Wh κ u := by
  have one : κ t ∈ s.order := e.symm ▸ s.order.one_mem
  have l (i : Evaluation T r) : sample F Wh κ 1 i ∈ s.order :=
    (coset_congruent hF hw h hw h D D (n := 1) (fun _ _ => rfl)
      hk one (.inl rfl) (ad_single _ _) i.adelic).1
  have b (i : Evaluation T r) : sample F Wh κ' (cy (r+2) K) i ∈ s.order :=
    (coset_congruent hF hw h hw h D D (n := 1) (fun _ _ => rfl)
      hk' two (.inr rfl) (ad_single _ _) i.adelic).1
  obtain ⟨a,p⟩ := Specialization.proportional l b fun n i j => by
    obtain ⟨c,v⟩ := pairs n i j
    exact ⟨c,v i (by simp),v j (by simp)⟩
  obtain ⟨c,z,d⟩ := place.nonzero_lift a
  refine ⟨fun g => c * κ' g,⟨fun g => congrArg _ (hk'.1 g),?_,
    mul_ne_zero z hk'.2.2.1,?_,fun g m => hk'.2.2.2.2 g (right_ne_zero_of_mul m)⟩,?_⟩
  · intro n g hn
    dsimp only
    rw [hk'.2.1 _ _ hn,mul_left_comm]
  · intro g y m u
    dsimp only
    rw [hk'.2.2.2.1 _ _ m u,mul_left_comm]
  intro x hx ξ y hy
  let i : Evaluation T r := ⟨x,hx,ξ,y,hy⟩
  have eq : WhittakerCosetSum (cy (r+2) K) Wh (fun g => c * κ' g) (gx F x ξ) y =
      c * sample F Wh κ' (cy (r+2) K) i := by
    unfold sample WhittakerCosetSum
    rw [mul_finsum]
    exact finsum_congr fun _ => mul_left_comm _ _ _
  rw [eq]
  have v := d.mul (show s.relates (sample F Wh κ' (cy (r+2) K) i) _ from
    ⟨(s.mem_order.mp (b i)).1,rfl⟩)
  exact ⟨(s.mem_order.mp (l i)).1,v.1,(p i).trans v.2.symm⟩

theorem compare_pairs (place : Place s) (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (hw : HasRankAndHeckeDeterminant F (r+2) w) (h : Sph F w Wh)
    (D : LaurentData s.order F w)
    (hk : Kap F t κ) (e : κ t = 1) (hk' : Kap F t' κ') (e' : κ' t' = 1)
    (pairs : ∀ (n : ℕ) (i j : Evaluation T r), Paired s (n+1) F Wh κ κ' i j) :
    ∃ u, Kap F t' u ∧ Compares s F T Wh κ u :=
  compare_integral_pairs place hF hw h D hk e hk' (e'.symm ▸ s.order.one_mem) pairs

open Lean in
run_cmd do
  for name in [``Specialization.proportional, ``Place.nonzero_lift, ``compare_integral_pairs, ``compare_pairs] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
