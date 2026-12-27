/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, YangBaxter/SiteOperator, Lemmas/YangBaxter/SiteOperator, Lemmas/YangBaxter/PureTensor.
-/
module

public import CatLib.LinearAlgebra.TensorPowerSites
public import Mathlib.RingTheory.TensorProduct.Finite
public import CatLib.LinearAlgebra.YangBaxter.PartialTrace
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic

@[expose] public section

/-!
# Operators acting on chosen tensor factors

For a module `V` and an index type `ι`, an endomorphism `A` of `V` acts on the tensor product
`⨂[k] _ : ι, V` through any one factor, and, when `V` is finite free, an endomorphism `X` of
`V ⊗ V` acts through any ordered pair of distinct factors.

## Main definitions

* `CatLib.YangBaxter.oneSite`: `A ↦ A` acting on the factor `i`, the identity on the other factors.
* `CatLib.YangBaxter.twoSite`: `X ↦ X` acting on the factors `(i, j)`.
* `CatLib.YangBaxter.lTensorAssoc`: `X ↦ id ⊗ X` on `(V ⊗ V) ⊗ V`.
* `CatLib.YangBaxter.adjacentSite`: `X ↦ Id^{⊗ i} ⊗ X ⊗ Id^{⊗ (n - i - 2)}` on the tensor power
  `⨂[k]^n V`.
-/

open TensorProduct

namespace CatLib.YangBaxter

variable {ι : Type*} [DecidableEq ι] (k : Type*) [CommRing k] (V : Type*) [AddCommGroup V]
  [Module k V]

/-- `oneSite k V i A` acts by the endomorphism `A` on the tensor factor with index `i` of
`⨂[k] _ : ι, V` and by the identity on all the other factors; `oneSite k V i` is a homomorphism
of algebras. -/
noncomputable def oneSite (i : ι) : Module.End k V →ₐ[k] Module.End k (⨂[k] _ : ι, V) :=
  AlgHom.ofLinearMap
    ((PiTensorProduct.mapMultilinear k (fun _ : ι => V) (fun _ : ι => V)).toLinearMap
      (fun _ => LinearMap.id) i)
    (by
      simp only [MultilinearMap.toLinearMap_apply, PiTensorProduct.mapMultilinear_apply]
      rw [Module.End.one_eq_id,
        Function.update_eq_self i (fun _ : ι => (LinearMap.id : V →ₗ[k] V))]
      exact PiTensorProduct.map_id)
    (by
      intro A B
      simp only [MultilinearMap.toLinearMap_apply, PiTensorProduct.mapMultilinear_apply]
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← PiTensorProduct.map_comp]
      congr 1
      funext j
      by_cases h : j = i
      · subst h
        simp
      · simp [h])

/-- On a pure tensor, `oneSite k V i A` replaces the entry `v i` by `A (v i)`. -/
theorem oneSite_tprod (i : ι) (A : Module.End k V) (v : ι → V) :
    oneSite k V i A (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (Function.update v i (A (v i))) := by
  change PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i A)
    (PiTensorProduct.tprod k v) = _
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- Operators acting on two different tensor factors commute. -/
theorem oneSite_commute {i j : ι} (h : i ≠ j) (A B : Module.End k V) :
    Commute (oneSite k V i A) (oneSite k V j B) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, oneSite_tprod]
  rw [Function.update_of_ne h, Function.update_of_ne h.symm, Function.update_comm h]

variable [Module.Free k V] [Module.Finite k V]

/-- `twoSite k V h X`, for two distinct indices `i ≠ j`, acts by the endomorphism `X` of `V ⊗ V`
on the pair of tensor factors `(i, j)` of `⨂[k] _ : ι, V` (the first factor of `V ⊗ V` being
the factor `i`) and by the identity on the other factors. It is the homomorphism of algebras
`End (V ⊗ V) → End (⨂[k] _ : ι, V)` that sends a tensor product of maps `A ⊗ B` to
`oneSite k V i A * oneSite k V j B`. -/
noncomputable def twoSite {i j : ι} (h : i ≠ j) :
    Module.End k (V ⊗[k] V) →ₐ[k] Module.End k (⨂[k] _ : ι, V) :=
  (Algebra.TensorProduct.lift (oneSite k V i) (oneSite k V j) (oneSite_commute k V h)).comp
    (endTensorEndAlgEquiv k V V).symm.toAlgHom

/-- The endomorphism `id ⊗ X` of `V ⊗ (V ⊗ V)`, for an endomorphism `X` of `V ⊗ V`, read as an
endomorphism of `(V ⊗ V) ⊗ V` through the associativity isomorphism of the tensor product. -/
noncomputable def lTensorAssoc (X : Module.End k (V ⊗[k] V)) :
    Module.End k ((V ⊗[k] V) ⊗[k] V) :=
  (TensorProduct.assoc k V V V).symm.toLinearMap ∘ₗ LinearMap.lTensor V X ∘ₗ
    (TensorProduct.assoc k V V V).toLinearMap

/-- `adjacentSite k V n i X` is the operator `Id^{⊗ i} ⊗ X ⊗ Id^{⊗ (n - i - 2)}` on the tensor
power `⨂[k]^n V`: the endomorphism `X` of `V ⊗ V` acts on the neighbouring tensor factors `i`
and `i + 1` (factors are numbered from `0`), the identity on the others. -/
noncomputable def adjacentSite (n : ℕ) (i : Fin (n - 1)) :
    Module.End k (V ⊗[k] V) →ₐ[k] Module.End k (⨂[k]^n V) :=
  twoSite k V (i := (⟨i.val, by omega⟩ : Fin n)) (j := (⟨i.val + 1, by omega⟩ : Fin n))
    (by simp [Fin.ext_iff])

end CatLib.YangBaxter

/-!
# Lemmas on operators acting on chosen tensor factors

Values of `CatLib.YangBaxter.twoSite` on tensor products of maps, commutation of operators acting on
disjoint sets of tensor factors, and the braid relation for the operators `adjacentSite` of a
solution of the Yang–Baxter equation.
-/

open TensorProduct

namespace CatLib.YangBaxter

variable {ι : Type*} [DecidableEq ι] {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V]
  [Module k V] [Module.Free k V] [Module.Finite k V]

/-- `twoSite` sends a tensor product of maps `A ⊗ B` to the product of `A` acting on the factor
`i` and `B` acting on the factor `j`. -/
theorem twoSite_map {i j : ι} (h : i ≠ j) (A B : Module.End k V) :
    twoSite k V h (TensorProduct.map A B) = oneSite k V i A * oneSite k V j B := by
  simp [twoSite]

/-- On a pure tensor, `twoSite k V h (A ⊗ B)` replaces the entries `v i`, `v j` by `A (v i)`,
`B (v j)`. -/
theorem twoSite_map_tprod {i j : ι} (h : i ≠ j) (A B : Module.End k V) (v : ι → V) :
    twoSite k V h (TensorProduct.map A B) (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (Function.update (Function.update v j (B (v j))) i (A (v i))) := by
  rw [twoSite_map, Module.End.mul_apply, oneSite_tprod, oneSite_tprod,
    Function.update_of_ne h]

/-- Operators acting on two disjoint pairs of tensor factors commute. -/
theorem twoSite_commute {i j l m : ι} (hij : i ≠ j) (hlm : l ≠ m) (hil : i ≠ l) (him : i ≠ m)
    (hjl : j ≠ l) (hjm : j ≠ m) (X Y : Module.End k (V ⊗[k] V)) :
    Commute (twoSite k V hij X) (twoSite k V hlm Y) := by
  induction X using end_tensor_induction with
  | hmap A B =>
    induction Y using end_tensor_induction with
    | hmap C D =>
      rw [twoSite_map, twoSite_map]
      exact ((oneSite_commute k V hil A C).mul_right (oneSite_commute k V him A D)).mul_left
        ((oneSite_commute k V hjl B C).mul_right (oneSite_commute k V hjm B D))
    | hadd Y Y' hY hY' =>
      rw [map_add]
      exact hY.add_right hY'
  | hadd X X' hX hX' =>
    rw [map_add]
    exact hX.add_left hX'

/-- An operator acting on a pair of tensor factors commutes with an operator acting on a third
factor. -/
theorem twoSite_oneSite_commute {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (X : Module.End k (V ⊗[k] V)) (C : Module.End k V) :
    Commute (twoSite k V hij X) (oneSite k V l C) := by
  induction X using end_tensor_induction with
  | hmap A B =>
    rw [twoSite_map]
    exact (oneSite_commute k V hil A C).mul_left (oneSite_commute k V hjl B C)
  | hadd X X' hX hX' =>
    rw [map_add]
    exact hX.add_left hX'

/-- `threeSite hij hil hjl X`, for pairwise distinct indices `i`, `j`, `l`, acts by the
endomorphism `X` of `(V ⊗ V) ⊗ V` on the tensor factors `(i, j, l)` of `⨂[k] _ : ι, V`. -/
noncomputable def threeSite {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    Module.End k ((V ⊗[k] V) ⊗[k] V) →ₐ[k] Module.End k (⨂[k] _ : ι, V) :=
  (Algebra.TensorProduct.lift (twoSite k V hij) (oneSite k V l)
    (twoSite_oneSite_commute hij hil hjl)).comp
    (endTensorEndAlgEquiv k (V ⊗[k] V) V).symm.toAlgHom

/-- `threeSite` sends `X ⊗ C` to the product of `X` acting on `(i, j)` and `C` acting on `l`. -/
theorem threeSite_map {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (X : Module.End k (V ⊗[k] V)) (C : Module.End k V) :
    threeSite hij hil hjl (TensorProduct.map X C) = twoSite k V hij X * oneSite k V l C := by
  simp [threeSite]

/-- `X ⊗ id` acting on the factors `(i, j, l)` is `X` acting on `(i, j)`. -/
theorem threeSite_rTensor {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (X : Module.End k (V ⊗[k] V)) :
    threeSite hij hil hjl (LinearMap.rTensor V X) = twoSite k V hij X := by
  rw [LinearMap.rTensor, threeSite_map]
  simp [← Module.End.one_eq_id]

/-- `id ⊗ X` acting on the factors `(i, j, l)` is `X` acting on `(j, l)`. -/
theorem threeSite_lTensorAssoc {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (X : Module.End k (V ⊗[k] V)) :
    threeSite hij hil hjl (lTensorAssoc k V X) = twoSite k V hjl X := by
  induction X using end_tensor_induction with
  | hmap A B =>
    have h : lTensorAssoc k V (TensorProduct.map A B) =
        TensorProduct.map (TensorProduct.map LinearMap.id A) B := by
      ext x y z
      simp [lTensorAssoc]
    rw [h, threeSite_map, twoSite_map, twoSite_map, ← Module.End.one_eq_id, map_one, one_mul]
  | hadd X X' hX hX' =>
    have h : lTensorAssoc k V (X + X') = lTensorAssoc k V X + lTensorAssoc k V X' := by
      simp [lTensorAssoc, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add]
    rw [h, map_add, map_add, hX, hX']

/-- A solution of the Yang–Baxter equation on `V ⊗ V` satisfies the braid relation when it acts
on the pairs of tensor factors `(i, j)` and `(j, l)`. -/
theorem twoSite_braid {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (X : Module.End k (V ⊗[k] V))
    (hX : LinearMap.rTensor V X ∘ₗ lTensorAssoc k V X ∘ₗ LinearMap.rTensor V X =
      lTensorAssoc k V X ∘ₗ LinearMap.rTensor V X ∘ₗ lTensorAssoc k V X) :
    twoSite k V hij X * twoSite k V hjl X * twoSite k V hij X =
      twoSite k V hjl X * twoSite k V hij X * twoSite k V hjl X := by
  have h := congrArg (threeSite hij hil hjl) hX
  simp only [← Module.End.mul_eq_comp, map_mul, threeSite_rTensor, threeSite_lTensorAssoc] at h
  simpa [mul_assoc] using h

/-- The operators `adjacentSite` at positions `i` and `j` with `i + 2 ≤ j` commute. -/
theorem adjacentSite_commute {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val)
    (X Y : Module.End k (V ⊗[k] V)) :
    Commute (adjacentSite k V n i X) (adjacentSite k V n j Y) := by
  refine twoSite_commute _ _ ?_ ?_ ?_ ?_ X Y <;> simp [Fin.ext_iff] <;> omega

/-- A solution of the Yang–Baxter equation on `V ⊗ V` satisfies the braid relation when it acts
at neighbouring positions `i` and `j = i + 1` of a tensor power. -/
theorem adjacentSite_braid {n : ℕ} {i j : Fin (n - 1)} (h : j.val = i.val + 1)
    (X : Module.End k (V ⊗[k] V))
    (hX : LinearMap.rTensor V X ∘ₗ lTensorAssoc k V X ∘ₗ LinearMap.rTensor V X =
      lTensorAssoc k V X ∘ₗ LinearMap.rTensor V X ∘ₗ lTensorAssoc k V X) :
    adjacentSite k V n i X * adjacentSite k V n j X * adjacentSite k V n i X =
      adjacentSite k V n j X * adjacentSite k V n i X * adjacentSite k V n j X := by
  have hj : adjacentSite k V n j X =
      twoSite k V (i := (⟨i.val + 1, by omega⟩ : Fin n)) (j := (⟨i.val + 2, by omega⟩ : Fin n))
        (by simp [Fin.ext_iff]) X := by
    unfold adjacentSite
    congr 2 <;> simp [h]
  rw [hj]
  exact twoSite_braid _ (by simp [Fin.ext_iff]) _ X hX

end CatLib.YangBaxter

open TensorProduct

namespace CatLib.YangBaxter

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
  [Module.Free k V] [Module.Finite k V]

/-- The two-site algebra homomorphism agrees with the adjacent tensor operator used for
tensor powers of Hopf algebra representations. -/
theorem adjacentSite_eq (n : ℕ) (i : Fin (n - 1)) (X : Module.End k (V ⊗[k] V)) :
    adjacentSite k V n i X = TensorPower.adjacentOperator k V n i X := by
  apply PiTensorProduct.ext
  ext v
  simp only [LinearMap.compMultilinearMap_apply]
  rw [TensorPower.adjacentOperator_tprod i
    (a := ⟨i.val, by omega⟩) (b := ⟨i.val + 1, by omega⟩)
    (by simp [Fin.ext_iff]) rfl rfl]
  unfold adjacentSite
  induction X using end_tensor_induction with
  | hmap A B =>
    rw [twoSite_map_tprod, TensorProduct.map_tmul, TensorPower.insertTwo_tmul,
      Function.update_comm (show (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ by
        simp [Fin.ext_iff])]
  | hadd X Y hX hY => rw [map_add, LinearMap.add_apply, hX, hY, LinearMap.add_apply, map_add]

/-- An operator `X` of `V ⊗ V` acting on the neighbouring factors `i`, `i + 1` of a tensor power
sends the pure tensor of `v` to the image of `X (v i ⊗ v (i + 1))` under `insertTwo`. -/
theorem adjacentSite_tprod (n : ℕ) (i : Fin (n - 1)) (X : Module.End k (V ⊗[k] V))
    (v : Fin n → V) :
    adjacentSite k V n i X (PiTensorProduct.tprod k v) =
      TensorPower.insertTwo (a := (⟨i.val, by omega⟩ : Fin n)) (b := (⟨i.val + 1, by omega⟩ : Fin n))
        (by simp [Fin.ext_iff]) v (X (v ⟨i.val, by omega⟩ ⊗ₜ[k] v ⟨i.val + 1, by omega⟩)) :=
  by rw [adjacentSite_eq]; exact TensorPower.adjacentOperator_tprod i _ rfl rfl X v

end CatLib.YangBaxter
