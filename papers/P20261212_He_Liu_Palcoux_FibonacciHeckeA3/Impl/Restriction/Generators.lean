/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Biregular
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.ModuleClasses

/-! # Recognition of the regular Hecke rules in Theorem 3.1

The dimension profile gives three generators of dimension `φ`. A commuting
pair has self-dual product of dimension `φ²`, and the column calculation
allows only one such product. Ordering the generators with noncommuting
neighbors, we apply two-sided exchange to reconstruct the full table.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter

open CategoryTheory MonoidalCategory Actions Biregular FusionCenter FusionCenter.Restriction
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem order_triple {ι : Type*} (P : ι → Prop) (E : ι → ι → Prop)
    (sym : ∀ i j, E i j → E j i)
    (disjoint : ∀ i j k, P i → P j → P k → i ≠ j → i ≠ k → E i j → E i k → j = k)
    {x y z : ι} (a : P x) (b : P y) (c : P z) (ab : x ≠ y) (ac : x ≠ z) (bc : y ≠ z) :
    ∃ G : Color → ι, Function.Injective G ∧ (∀ c, P (G c)) ∧
      ¬ E (G s₁) (G s₂) ∧ ¬ E (G s₂) (G s₃) := by
  have mk (i j k : ι) (u : P i) (v : P j) (w : P k) (p : i ≠ j) (q : i ≠ k) (r : j ≠ k)
      (f : ¬ E i j) (g : ¬ E j k) : ∃ G : Color → ι, Function.Injective G ∧ (∀ c, P (G c)) ∧
      ¬ E (G s₁) (G s₂) ∧ ¬ E (G s₂) (G s₃) := by
    have three : ∀ c : Color, c = 0 ∨ c = 1 ∨ c = 2 := by decide
    refine ⟨![i,j,k], ?_, ?_, f,g⟩
    · intro a b eq
      rcases three a with rfl|rfl|rfl <;> rcases three b with rfl|rfl|rfl
      · rfl
      · exact (p eq).elim
      · exact (q eq).elim
      · exact (p eq.symm).elim
      · rfl
      · exact (r eq).elim
      · exact (q eq.symm).elim
      · exact (r eq.symm).elim
      · rfl
    · intro a
      rcases three a with rfl|rfl|rfl
      · exact u
      · exact v
      · exact w
  by_cases h : E x y
  · exact mk x z y a c b ac ab bc.symm (fun e => bc (disjoint x y z a b c ab ac h e))
      (fun e => ac (disjoint y x z b a c ab.symm bc (sym _ _ h) (sym _ _ e)))
  by_cases l : E y z
  · exact mk y x z b a c ab.symm bc ac (fun e => h (sym _ _ e))
      (fun e => ab.symm (disjoint z y x c b a bc.symm ac.symm (sym _ _ l) (sym _ _ e)))
  exact mk x y z a b c ab ac bc h l

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (h : HeckeCenter C)
    (hm : h.m = candidate 0 0)
local notation "u₀" => fusionUnitClass (C := C) ℂ
local notation "F" => simpleFusionMatrix (C := C) ℂ
local notation "δ" => fusionDualClass (C := C) ℂ
local notation "I" => SimpleClass C

variable [Fintype (SimpleClass C)]
include hm

private theorem commuting_square (i j : I) (a : h.wt i = (0,1)) (b : h.wt j = (0,1))
    (ne : i ≠ j) (comm : F i * F j = F j * F i) :
    ∃ k : I, fusionFPDim ℂ k.rep = φ^2 ∧ δ k = k ∧ F i * F j = F k := by
  obtain ⟨k,d,e⟩ := h.phi_product hm i j a b ne.symm
  refine ⟨k,d,?_,e⟩
  apply (simpleFusionMatrix_linearIndependent ℂ).injective
  rw [simpleFusionMatrix_dual,← e, Matrix.transpose_mul,← simpleFusionMatrix_dual,
    ← simpleFusionMatrix_dual, dual_eq (h.fib hm i a), dual_eq (h.fib hm j b),comm]

private theorem ordered_generators (e : Fin 24 ≃ I)
    (d : ∀ i, fusionFPDim ℂ (e i).rep = φ ^ rank24.height i) :
    ∃ G : Color → I, Function.Injective G ∧ (∀ c, h.wt (G c) = (0,1)) ∧
      F (G s₁) * F (G s₂) ≠ F (G s₂) * F (G s₁) ∧
      F (G s₂) * F (G s₃) ≠ F (G s₃) * F (G s₂) := by
  have p (i) (hi : rank24.height i = 1) : h.wt (e i) = (0,1) := by
    have q : ((h.wt (e i)).1 : ℝ) + (h.wt (e i)).2 * φ =
        ((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * φ := by
      rw [← h.wt_dim hm,d,hi]
      simp
    exact Prod.ext (GoldenRatio.coeff_nat q).1 (GoldenRatio.coeff_nat q).2
  refine order_triple (fun i => h.wt i = (0,1)) (fun i j => F i * F j = F j * F i)
    (fun _ _ t => t.symm) ?_ (p 1 rfl) (p 2 rfl) (p 3 rfl)
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  intro i j k a b c u v f g
  obtain ⟨s,d₁,h₁,p₁⟩ := h.commuting_square hm i j a b u f
  obtain ⟨t,d₂,h₂,p₂⟩ := h.commuting_square hm i k a c v g
  have eq : F i * F j = F i * F k := by rw [p₁,p₂,h.unique_square hm d₁ d₂ h₁ h₂]
  apply (simpleFusionMatrix_linearIndependent ℂ).injective
  have q := congrArg (F i * ·) eq
  rw [← mul_assoc,← mul_assoc,(h.fib hm i a).quadratic,add_mul,add_mul,one_mul,one_mul,eq] at q
  exact add_right_cancel q

private theorem identify_generators (e : Fin 24 ≃ I) (unit : e 0 = u₀)
    (d : ∀ i, fusionFPDim ℂ (e i).rep = φ ^ rank24.height i) :
    ∃ g : Fin 24 ≃ I, g 0 = u₀ ∧
      (∀ c, Nonempty ((g (generator c)).repᘁ ≅ (g (generator c)).rep)) ∧
      (∀ v c j, categoryTable ℂ g v (generator c) j = rank24.N c v j) := by
  obtain ⟨G,inj,p,ab,bc⟩ := h.ordered_generators hm e d
  let H := fun i => rank24.height (e.symm i)
  have height (i) : H (e i) = rank24.height i := by simp [H]
  have power (i) : φ ^ H i = fusionFPDim ℂ i.rep := by
    change φ ^ rank24.height (e.symm i) = _
    rw [← d,e.apply_symm_apply]
  have mono : Function.Injective (fun i : ℕ => φ ^ i) :=
    (pow_right_strictMono₀ Real.one_lt_goldenRatio).injective
  have rev (i) : H (δ i) = H i := mono (by dsimp only; rw [power,power,dual_dim])
  let L := fun c => (h.fib hm (G c) (p c)).partner
  let R := fun c => (fib_right (h.fib hm (G c) (p c))).partner
  have step (c i) (z : F (G c) i i = 0) : H (L c i) = H i + 1 := by
    apply mono
    change φ ^ H (L c i) = φ ^ (H i + 1)
    have w : h.wt (L c i) = FourPivot.increase (h.wt i) :=
      h.matchingPartner hm (G c) (p c) i z
    rw [pow_succ,power,power,h.wt_dim hm,h.wt_dim hm i,w]
    simp only [FourPivot.increase,Nat.cast_add]
    linear_combination -((h.wt i).2 : ℝ) * Real.goldenRatio_sq
  have total (c i) : (F (G c) i i = 0 ∧ H (L c i) = H i + 1) ∨
      (F (G c) i i = 1 ∧ H i = H (L c i) + 1) := by
    have fib' := h.fib hm (G c) (p c)
    rcases fib'.diag i with z|z
    · exact .inl ⟨z,step c i z⟩
    have q := fib'.one_loop i
    have t := step c (L c i) (by change F (G c) (fib'.partner i) (fib'.partner i) = 0; omega)
    rw [show L c (L c i) = i from fib'.involutive i] at t
    exact .inr ⟨z,t⟩
  have rt (c i) : R c i = δ (L c (δ i)) := right_neighbor (h.fib hm (G c) (p c)) i
  have lt (c) : L c u₀ = G c := left_unit (h.fib hm (G c) (p c))
  have adj (a b : Color) (ne : a ≠ b) (f : F (G a) * F (G b) ≠ F (G b) * F (G a)) :
      L a (L b u₀) ≠ L b (L a u₀) := by
    rw [lt,lt]
    obtain ⟨x,_,sx⟩ := h.phi_product hm _ _ (p a) (p b) (inj.ne ne.symm)
    obtain ⟨y,_,sy⟩ := h.phi_product hm _ _ (p b) (p a) (inj.ne ne)
    intro z
    have eq : x = y := (product_partner (h.fib hm _ (p a)) _ _ sx).symm.trans
      (z.trans (product_partner (h.fib hm _ (p b)) _ _ sy))
    exact f (by rw [sx,sy,eq])
  let S : Exchange.System I := {
    root := u₀, H := H, L := L, R := R, rev := δ
    base := by rw [← unit,height];rfl
    root_rev := dual_unit
    root_eq := fun c => by rw [rt,dual_unit,lt,dual_eq (h.fib hm _ (p c))]
    distinct := by intro i j z; dsimp only at z; rw [lt,lt] at z; exact inj z
    inverse := fun c => (h.fib hm _ (p c)).involutive
    step := fun c i => (total c i).imp And.right And.right
    swap := fun c i => by rw [rt,fusionDualClass_involutive ℂ _]
    height_rev := rev
    commute := fun c b i => ((h.fib hm _ (p c)).commute_partner
      (fib_right (h.fib hm _ (p b))) (commute _ _ (h.fib hm _ (p b))) i).symm
    change := fun c b i asc desc => by
      have u := total c i
      have v := total c (R b i)
      exact change_of_descent (h.fib hm _ (p c)) (fib_right (h.fib hm _ (p b)))
        (commute _ _ (h.fib hm _ (p b))) i (by omega)
        (by change F (G c) (R b i) (R b i) = 1; omega)
    adjacent₁ := adj _ _ (by decide) ab
    adjacent₂ := adj _ _ (by decide) bc
  }
  obtain ⟨g,z,gen,len,matchR⟩ := S.identify e height
  have gt (c) : g (generator c) = G c := (gen c).trans (lt c)
  change ∀ i, H (g i) = rank24.height i at len
  change ∀ c i, R c (g i) = g (rank24.mate c i) at matchR
  refine ⟨g,z,fun c => ?_, fun v c j => ?_⟩
  · rw [gt]
    exact h.wt_selfdual hm _ (p c)
  have stepr (i) (z : right (G c) i i = 0) : H (R c i) = H i + 1 := by
    rw [rt,rev,step c _ z,rev]
  have eq := Biregular.entries (fib_right (h.fib hm _ (p c))) H stepr (g v) (g j)
  change right (G c) (g v) (g j) = (if R c (g v) = g j then 1 else 0) +
    (if H (R c (g v)) < H (g v) ∧ g v = g j then 1 else 0) at eq
  rw [right_apply,matchR,len,len,g.injective.eq_iff,g.injective.eq_iff,← gt] at eq
  apply Int.natCast_inj.mp
  change F (g v) (g j) (g (generator c)) = _
  rw [eq]
  simp only [Triple.N,Matrix.of_apply,Nat.cast_add,apply_ite (Nat.cast : ℕ → ℤ),
    Nat.cast_one,Nat.cast_zero]
  split_ifs <;> rfl

omit [Fintype (SimpleClass C)] in
/-- The full marked fusion table follows from the vacuum of the dual. -/
theorem regular_table :
    ∃ g : Fin 24 ≃ I, g 0 = u₀ ∧
      (∀ c, Nonempty ((g (generator c)).repᘁ ≅ (g (generator c)).rep)) ∧
      (∀ v c j, categoryTable ℂ g v (generator c) j = rank24.N c v j) := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨e,z,d⟩ := h.regular_dims hm
  apply h.identify_generators hm e z
  intro i
  change ∀ j : Fin 24, fusionFPDim ℂ (e j).rep = Row.r24.dim j at d
  rw [d,Row.hecke_dim,Exchange.length_word]

omit hm in
/-- Theorem 3.1 in the universe of CatLib's module categories. -/
theorem hecke_rules {D : Type*} [Category.{0} D] [FusionCategory ℂ D]
    (k : HeckeCenter D) (hk : k.m = candidate 0 0) : Nonempty (HeckeRules D) := by
  obtain ⟨g,z,sd,f⟩ := k.regular_table hk
  exact ⟨⟨g,z,fun c => (sd c).some,f⟩⟩

end CatLib.MoritaClassification.HeckeCenter
