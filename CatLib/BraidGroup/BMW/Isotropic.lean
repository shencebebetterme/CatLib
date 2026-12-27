/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/BMW/HeckeQuotient.
-/
module

public import CatLib.BraidGroup.BMW.HeckeQuotient
public import CatLib.BraidGroup.Hecke.WordRepresentation
public import CatLib.BraidGroup.BMW.Extend
public import CatLib.BraidGroup.BMW.Generation
public import CatLib.BraidGroup.BMW.MarkovTrace
public import CatLib.BraidGroup.Hecke.GenericSemisimple
public import CatLib.LinearAlgebra.YangBaxter.SiteOperator
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

@[expose] public section

open TensorProduct

namespace CatLib.BMW

namespace Datum

variable {F : Type*} [Field F] {ι : Type} {V : Type*} [AddCommGroup V] [Module F V]
  (b : Module.Basis ι F V) {I : Type*} (φ : I → ι)

/-- The linear map from the free module on the words of length `n` in the index type of a
family of basis vectors to the `n`-th tensor power: a word goes to the tensor of the basis
vectors of its letters. -/
noncomputable def wordTensor (n : ℕ) : ((Fin n → I) →₀ F) →ₗ[F] ⨂[F]^n V :=
  Finsupp.linearCombination F fun f : Fin n → I => PiTensorProduct.tprod F fun j => b (φ (f j))

variable {φ}

/-- The value of `wordTensor` on the basis vector of a word. -/
theorem wordTensor_bas {n : ℕ} (f : Fin n → I) :
    wordTensor b φ n (CatLib.HeckeAlgebra.WordOperators.bas f) =
      PiTensorProduct.tprod F fun j => b (φ (f j)) := by
  rw [wordTensor, CatLib.HeckeAlgebra.WordOperators.bas, Finsupp.linearCombination_single, one_smul]

/-- The tensors of the basis vectors along the words in an injective family are linearly
independent: `wordTensor` is injective. -/
theorem wordTensor_injective (hφ : Function.Injective φ) (n : ℕ) :
    Function.Injective (wordTensor b φ n) := by
  have hli : LinearIndependent F fun f : Fin n → I =>
      PiTensorProduct.tprod F fun j => b (φ (f j)) := by
    have h1 := (_root_.Basis.piTensorProduct fun _ : Fin n => b).linearIndependent
    have h2 : Function.Injective fun (f : Fin n → I) (j : Fin n) => φ (f j) :=
      fun f g hfg => funext fun j => hφ (congrFun hfg j)
    have h3 := h1.comp _ h2
    have e : (fun f : Fin n → I => PiTensorProduct.tprod F fun j => b (φ (f j))) =
        ⇑(_root_.Basis.piTensorProduct fun _ : Fin n => b) ∘
          fun (f : Fin n → I) (j : Fin n) => φ (f j) :=
      funext fun f => (_root_.Basis.piTensorProduct_apply _ _).symm
    rw [e]
    exact h3
  exact hli

variable [Fintype ι] [DecidableEq ι] (d : Datum F F ι) [LinearOrder I]

variable (φ) in
/-- A family of indices of a braiding datum, indexed by a linearly ordered type, is isotropic
when the cap vanishes on every pair of its members and the braiding acts on the tensors of its
members as the braiding of a Hecke algebra: `e_u ⊗ e_v` goes to `e_v ⊗ e_u`, times `q` if
`u = v`, plus `(q - q⁻¹) e_u ⊗ e_v` if `v < u`. -/
structure IsIsotropic : Prop where
  /-- The family has no repetition. -/
  injective : Function.Injective φ
  /-- The cap vanishes on the family. -/
  D_eq_zero : ∀ u v, d.D (φ u) (φ v) = 0
  /-- The braiding on the family. -/
  X_eq : ∀ (u v : I) (p r : ι), d.X p r (φ u) (φ v) =
    (if p = φ v ∧ r = φ u then (if u = v then d.q else 1) else 0) +
      (if p = φ u ∧ r = φ v ∧ v < u then d.q - d.q⁻¹ else 0)

variable {d}

/-- The braiding operator on a tensor of two members of an isotropic family. -/
theorem IsIsotropic.opX_tmul (h : d.IsIsotropic φ) (u v : I) :
    d.opX b (b (φ u) ⊗ₜ[F] b (φ v)) =
      (if u = v then d.q else 1) • (b (φ v) ⊗ₜ[F] b (φ u)) +
        (if v < u then d.q - d.q⁻¹ else 0) • (b (φ u) ⊗ₜ[F] b (φ v)) := by
  rw [opX, op₂_tmul]
  simp only [matX, Matrix.of_apply, h.X_eq, add_smul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single (φ v), Finset.sum_eq_single (φ u)]
    · rw [ite_eq_left ⟨rfl, rfl⟩]
    · intro r _ hr
      rw [ite_eq_right (fun hc => hr hc.2), zero_smul]
    · intro hc
      exact absurd (Finset.mem_univ _) hc
    · intro p _ hp
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [ite_eq_right (fun hc => hp hc.1), zero_smul]
    · intro hc
      exact absurd (Finset.mem_univ _) hc
  · rw [Finset.sum_eq_single (φ u), Finset.sum_eq_single (φ v)]
    · by_cases hvu : v < u
      · rw [ite_eq_left ⟨rfl, rfl, hvu⟩, ite_eq_left hvu]
      · rw [ite_eq_right (fun hc => hvu hc.2.2), ite_eq_right hvu]
    · intro r _ hr
      rw [ite_eq_right (fun hc => hr hc.2.1), zero_smul]
    · intro hc
      exact absurd (Finset.mem_univ _) hc
    · intro p _ hp
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [ite_eq_right (fun hc => hp hc.1), zero_smul]
    · intro hc
      exact absurd (Finset.mem_univ _) hc

section Site

open CatLib.HeckeAlgebra.WordOperators CatLib.YangBaxter

variable [FiniteDimensional F V]

/-- On the tensors of the members of an isotropic family along words, the braiding operator at
position `k` is `q⁻¹` times the generator of the Hecke algebra with parameter `q ^ 2` in its
representation on words. -/
theorem IsIsotropic.siteX_wordTensor (h : d.IsIsotropic φ) {n : ℕ} (k : Fin (n - 1))
    (f : Fin n → I) :
    d.siteX b n k (wordTensor b φ n (bas f)) =
      wordTensor b φ n
        (d.q⁻¹ • op (d.q * d.q) d.q (fun _ => d.q * d.q) (posL k) (posR k) (bas f)) := by
  have hq := d.hq
  have hne : (posL k : Fin n) ≠ posR k := by
    intro hc
    have := congrArg Fin.val hc
    simp only [posL, posR] at this
    omega
  have hU1 : Function.update (Function.update (fun j => b (φ (f j))) (posL k)
      (b (φ (f (posR k))))) (posR k) (b (φ (f (posL k)))) =
      fun j => b (φ ((f ∘ Equiv.swap (posL k) (posR k)) j)) := by
    funext t
    by_cases h1 : t = posR k
    · subst h1
      simp
    · by_cases h2 : t = posL k
      · subst h2
        simp [Function.update_of_ne hne]
      · simp [Function.update_of_ne h1, Function.update_of_ne h2,
          Equiv.swap_apply_of_ne_of_ne h2 h1]
  have hU2 : Function.update (Function.update (fun j => b (φ (f j))) (posL k)
      (b (φ (f (posL k))))) (posR k) (b (φ (f (posR k)))) = fun j => b (φ (f j)) := by
    rw [Function.update_eq_self_iff.2 rfl, Function.update_eq_self_iff.2 rfl]
  have hL : d.siteX b n k (wordTensor b φ n (bas f)) =
      (if f (posL k) = f (posR k) then d.q else 1) •
          wordTensor b φ n (bas (f ∘ Equiv.swap (posL k) (posR k))) +
        (if f (posR k) < f (posL k) then d.q - d.q⁻¹ else 0) • wordTensor b φ n (bas f) := by
    rw [wordTensor_bas, wordTensor_bas, siteX, adjacentSite_tprod]
    change TensorPower.insertTwo hne _ (d.opX b (b (φ (f (posL k))) ⊗ₜ[F] b (φ (f (posR k))))) = _
    rw [h.opX_tmul, map_add, map_smul, map_smul, TensorPower.insertTwo_tmul, TensorPower.insertTwo_tmul, hU1, hU2]
  rw [hL, map_smul, op_bas, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul]
  rcases lt_trichotomy (f (posL k)) (f (posR k)) with hlt | heq | hgt
  · rw [ite_eq_right hlt.ne, ite_eq_right (not_lt.2 hlt.le), alpha_of_lt _ _ hlt, beta_of_lt _ hlt,
      mul_zero, zero_smul, add_zero, zero_add, inv_mul_cancel₀ hq]
  · have hsw : f ∘ Equiv.swap (posL k) (posR k) = f := by
      funext t
      by_cases h1 : t = posR k
      · subst h1
        simp [heq]
      · by_cases h2 : t = posL k
        · subst h2
          simp [heq]
        · simp [Equiv.swap_apply_of_ne_of_ne h2 h1]
    rw [ite_eq_left heq, ite_eq_right (by rw [heq]; exact lt_irrefl _), heq, alpha_self, beta_self, hsw,
      mul_zero, zero_smul, add_zero, add_zero]
    congr 1
    field_simp
  · rw [ite_eq_right hgt.ne', ite_eq_left hgt, alpha_of_gt _ _ hgt, beta_of_gt _ hgt, inv_mul_cancel₀ hq,
      add_comm]
    congr 2
    field_simp

end Site

section Kauffman

open CatLib.HeckeAlgebra.WordOperators

variable (d) (i : F) (hi : i * i = -1)

/-- The unit `-(i q)` by which the generators of the Hecke algebra are rescaled. -/
def heckeScale : Fˣ where
  val := -(i * d.q)
  inv := i * d.q⁻¹
  val_inv := by
    have hq := d.hq
    field_simp
    linear_combination -hi
  inv_val := by
    have hq := d.hq
    field_simp
    linear_combination -hi

variable (z : Fˣ) (hz : (z : F) = i * (d.q - d.q⁻¹))

/-- The Hecke algebra with the quadratic relation `T ^ 2 = z T - 1`, `z = i (q - q⁻¹)`, is the
Hecke algebra with the relation `T ^ 2 = (q ^ 2 - 1) T + q ^ 2`: rescale the generators by
`-(i q)`. -/
noncomputable def heckeEquiv (n : ℕ) :
    CatLib.HeckeAlgebra F (z : F) (-1) n ≃ₐ[F] CatLib.HeckeAlgebra F (d.q * d.q - 1) (d.q * d.q) n :=
  CatLib.HeckeAlgebra.rescale (d.heckeScale i hi)⁻¹ (by
    have hq := d.hq
    rw [hz]
    change i * (d.q - d.q⁻¹) = (i * d.q⁻¹) * _
    field_simp) (by
    have hq := d.hq
    change -1 = (i * d.q⁻¹) * (i * d.q⁻¹) * _
    field_simp
    linear_combination -hi)

/-- The rescaling sends the generator `T k` to `i q⁻¹ • T k`. -/
theorem heckeEquiv_T (n : ℕ) (k : Fin (n - 1)) :
    d.heckeEquiv i hi z hz n (CatLib.HeckeAlgebra.T (z : F) (-1) k) =
      (i * d.q⁻¹) • CatLib.HeckeAlgebra.T (d.q * d.q - 1) (d.q * d.q) k := by
  exact CatLib.HeckeAlgebra.rescale_T _ _ _ _

variable [FiniteDimensional F V] (a : Fˣ) (ha : (a : F) = -(i * d.a))

variable {d} in
/-- On the tensors of the members of an isotropic family along words, the tensor representation
of the Birman–Murakami–Wenzl algebra is the representation of the Hecke algebra on words,
composed with the quotient map onto the Hecke algebra. -/
theorem IsIsotropic.rep_wordTensor (h : d.IsIsotropic φ) (n : ℕ) (x : CatLib.BMWAlgebra F a z n)
    (y : (Fin n → I) →₀ F) :
    d.rep b i hi a z ha hz n x (wordTensor b φ n y) =
      wordTensor b φ n (CatLib.HeckeAlgebra.WordOperators.rep (d.q * d.q) d.q (fun _ => d.q * d.q) rfl
        (fun _ => Or.inl rfl) n (d.heckeEquiv i hi z hz n (CatLib.BMWAlgebra.toHecke a z n x)) y) := by
  induction x using CatLib.BMWAlgebra.induction_g generalizing y with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      LinearMap.smul_apply, Module.End.one_apply, Module.End.one_apply, map_smul]
  | g k =>
    rw [rep_g, CatLib.BMWAlgebra.toHecke_g, heckeEquiv_T, map_smul, rep_T]
    have key : (i • d.siteX b n k) ∘ₗ wordTensor b φ n =
        wordTensor b φ n ∘ₗ ((i * d.q⁻¹) • op (d.q * d.q) d.q (fun _ => d.q * d.q)
          (posL k) (posR k)) :=
      hom_ext_bas fun f => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          h.siteX_wordTensor, LinearMap.smul_apply, map_smul, map_smul, smul_smul]
    exact LinearMap.congr_fun key y
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, h₁, h₂, map_add, map_add, map_add, LinearMap.add_apply,
      map_add]
  | mul x₁ x₂ h₁ h₂ =>
    rw [map_mul, Module.End.mul_apply, h₂, h₁, map_mul, map_mul, map_mul, Module.End.mul_apply]

variable {d} in
/-- An element of the Birman–Murakami–Wenzl algebra that acts by zero on the tensor power of a
braiding datum with an isotropic family having at least as many members as there are strands
lies in the kernel of the quotient map onto the Hecke algebra. -/
theorem IsIsotropic.toHecke_eq_zero_of_rep_eq_zero (h : d.IsIsotropic φ) {n : ℕ}
    (f₀ : Fin n → I) (hf₀ : Function.Injective f₀) (t : CatLib.BMWAlgebra F a z n)
    (ht : d.rep b i hi a z ha hz n t = 0) : CatLib.BMWAlgebra.toHecke a z n t = 0 := by
  have h1 := h.rep_wordTensor b i hi z hz a ha n t (bas f₀)
  rw [ht, LinearMap.zero_apply] at h1
  have h2 : orbit (d.q * d.q) d.q (fun _ => d.q * d.q) rfl (fun _ => Or.inl rfl) f₀
      (d.heckeEquiv i hi z hz n (CatLib.BMWAlgebra.toHecke a z n t)) = 0 :=
    wordTensor_injective b h.injective n (h1.symm.trans (map_zero _).symm)
  have h3 := orbit_injective (d.q * d.q) d.q (fun _ => d.q * d.q) rfl (fun _ => Or.inl rfl)
    d.hq f₀ hf₀ (h2.trans (map_zero _).symm)
  exact (d.heckeEquiv i hi z hz n).injective (h3.trans (map_zero _).symm)

end Kauffman

/-- The new lowest index of the one-step extension of a braiding datum extends an isotropic
family, as its last member. -/
theorem IsIsotropic.extend {m : ℕ} {φ : Fin m → ι} (h : d.IsIsotropic φ) :
    d.extend.IsIsotropic
      (Fin.lastCases Ext3.lo fun u => Ext3.mid (φ u) : Fin (m + 1) → Ext3 ι) := by
  refine ⟨fun u v huv => ?_, fun u v => ?_, fun u v p r => ?_⟩
  · induction u using Fin.lastCases with
    | last =>
      induction v using Fin.lastCases with
      | last => rfl
      | cast v => simp at huv
    | cast u =>
      induction v using Fin.lastCases with
      | last => simp at huv
      | cast v =>
        simp only [Fin.lastCases_castSucc, Ext3.mid.injEq] at huv
        rw [h.injective huv]
  · change extD d _ _ = 0
    induction u using Fin.lastCases with
    | last =>
      induction v using Fin.lastCases with
      | last => simp [extD]
      | cast v => simp [extD]
    | cast u =>
      induction v using Fin.lastCases with
      | last => simp [extD]
      | cast v => simp [extD, h.D_eq_zero]
  · change extX d _ _ _ _ = _
    have hq : d.extend.q = d.q := rfl
    have hnl : ∀ u : Fin m, ¬Fin.last m < u.castSucc := fun u => (Fin.castSucc_lt_last u).asymm
    rw [hq]
    induction u using Fin.lastCases with
    | last =>
      induction v using Fin.lastCases with
      | last =>
        rcases p with _ | p | _ <;> rcases r with _ | r | _ <;> simp [extX]
      | cast v =>
        rcases p with _ | p | _ <;> rcases r with _ | r | _ <;>
          simp [extX, Fin.castSucc_lt_last, eq_comm]
    | cast u =>
      induction v using Fin.lastCases with
      | last =>
        rcases p with _ | p | _ <;> rcases r with _ | r | _ <;>
          simp [extX, hnl, eq_comm]
      | cast v =>
        rcases p with _ | p | _ <;> rcases r with _ | r | _ <;>
          simp [extX, h.X_eq, h.D_eq_zero]

end Datum

/-- The lowest indices added by the `m` steps of an iterated extension, the newest last. -/
def loIdx (ι : Type) : ∀ m, Fin m → Idx ι m
  | 0 => Fin.elim0
  | m + 1 => Fin.lastCases Ext3.lo fun u => Ext3.mid (loIdx ι m u)

namespace Datum

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The lowest indices added by the steps of an iterated extension form an isotropic family. -/
theorem iter_isIsotropic (d : Datum F F ι) : ∀ m, (d.iter m).IsIsotropic (loIdx ι m)
  | 0 => ⟨fun u => u.elim0, fun u => u.elim0, fun u => u.elim0⟩
  | m + 1 => (iter_isIsotropic d m).extend

/-- An element of the Birman–Murakami–Wenzl algebra on at most `m` strands that acts by zero on
the tensor power of the `m`-fold extension of a braiding datum lies in the kernel of the quotient
map onto the Hecke algebra. -/
theorem toHecke_eq_zero_of_iter_rep_eq_zero (d : Datum F F ι) (m : ℕ) {V : Type*}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (b : Module.Basis (Idx ι m) F V)
    (i : F) (hi : i * i = -1) (a z : Fˣ) (ha : (a : F) = -(i * (d.iter m).a))
    (hz : (z : F) = i * ((d.iter m).q - (d.iter m).q⁻¹)) {k : ℕ} (hk : k ≤ m)
    (t : CatLib.BMWAlgebra F a z k) (ht : (d.iter m).rep b i hi a z ha hz k t = 0) :
    CatLib.BMWAlgebra.toHecke a z k t = 0 :=
  (iter_isIsotropic d m).toHecke_eq_zero_of_rep_eq_zero b i hi z hz a ha (Fin.castLE hk)
    (Fin.castLE_injective hk) t ht

end Datum

end CatLib.BMW
