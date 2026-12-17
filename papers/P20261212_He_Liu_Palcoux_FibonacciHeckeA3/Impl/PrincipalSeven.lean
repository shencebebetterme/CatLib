/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Principal
public import CatLib.TensorCategory.Semisimple.GrothendieckRing

/-! # Noncommutativity from the principal graph

Let B be the Gram of the incidence matrix minus the identity. Rigidity
identifies B as right multiplication by the simple at vertex 2. Every
left multiplication commutes with B. Two integer test matrices pair
with these commutator equations to show that vertices 3 and 6 cannot
commute. This does not require the index, dimensions, or center data.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Principal
open CategoryTheory MonoidalCategory MonoidalLeftAction Matrix
open scoped Classical MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

abbrev Mat := Matrix (Fin 7) (Fin 7) ℤ

def B : Mat := !![
  0,0,1,0,0,0,0;
  0,4,1,1,2,1,1;
  1,1,1,0,0,0,0;
  0,1,0,0,0,1,0;
  0,2,0,0,1,0,1;
  0,1,0,1,0,1,0;
  0,1,0,0,1,0,0]

private theorem symm : Bᵀ = B := by ext i j; revert i j; decide +kernel

private theorem gram : ∀ i j, (∑ k, (graph i k : ℤ) * graph j k) =
    (if i = j then 1 else 0) + B i j := by decide +kernel

private def U : Mat := !![
  0,1,0,0,0,0,0;
  0,1,0,2,0,-1,1;
  0,0,0,-1,1,1,0;
  0,1,0,-3,0,1,-1;
  0,1,0,-3,0,2,-1;
  0,0,0,0,1,0,0;
  0,-1,1,2,1,0,0]

private def V : Mat := !![
  0,-2,-1,0,-2,0,0;
  -1,1,1,1,-1,0,3;
  0,0,0,0,0,2,-3;
  0,0,0,0,3,0,-3;
  1,1,-1,-1,2,0,-3;
  0,1,-1,-1,0,0,0;
  0,0,0,0,1,0,0]

private def R : Mat := !![
  0,4,1,2,1,0,1;
  0,0,0,0,0,0,0;
  0,0,0,0,0,0,0;
  0,0,1,0,0,0,0;
  0,0,0,0,0,0,0;
  0,0,0,1,0,0,1;
  1,-1,0,0,-1,0,0]

private def S : Mat := !![
  -1,-13,-3,-2,-6,-4,-1;
  3,0,0,0,0,0,0;
  1,0,0,1,0,0,0;
  1,1,0,0,1,0,0;
  0,0,0,0,0,0,0;
  0,0,0,1,0,0,1;
  0,0,0,0,0,0,1]

private theorem test₁ : R = U * B - B * U := by ext i j; revert i j; decide +kernel
private theorem test₂ : S = V * B - B * V := by ext i j; revert i j; decide +kernel

private theorem test (X W : Mat) (h : X * B = B * X) :
    (Xᵀ * (W * B - B * W)).trace = 0 := by
  have e := congrArg Matrix.transpose h
  rw [transpose_mul,transpose_mul,symm] at e
  rw [Matrix.mul_sub,trace_sub,trace_mul_cycle',← Matrix.mul_assoc,e,Matrix.mul_assoc,sub_self]

private theorem obstruction (t : FusionTable 7) {d : Fin 7 → Fin 7}
    (law : t.Laws 0 d) (b : ∀ i j, (t i 2 j : ℤ) = B i j)
    (swap : ∀ i, t 3 6 i = t 6 3 i) : False := by
  let L (i : Fin 7) : Mat := Matrix.of fun j k => (t i j k : ℤ)
  have comm (i) : L i * B = B * L i := by
    ext j k
    simp only [Matrix.mul_apply,L,Matrix.of_apply,← b,← Nat.cast_mul,← Nat.cast_sum]
    exact congrArg Nat.cast (law.assoc i j 2 k)
  have u := test (L 3) U (comm 3)
  have v := test (L 6) V (comm 6)
  rw [← test₁] at u
  rw [← test₂] at v
  norm_num [trace,Matrix.mul_apply,R,S,L,Fin.sum_univ_succ,law.rightUnit,swap] at u v
  omega

variable {A : FusionModel.{0,0,0} ℂ} (P : Principal A)

theorem column (i j : Fin 7) : (categoryTable ℂ P.e i 2 j : ℤ) = B i j := by
  let := SimpleClass.fintype ℂ A.carrier
  let := Fintype.ofEquiv (Fin 7) P.y
  let X (i : Fin 7) := (P.e i).rep
  let T (a : A.carrier) := moduleActionMatrix (M := P.odd.carrier) ℂ a
  have incidence (v a : Fin 7) : T (X v) (P.y a) (P.y 0) = (graph v a : ℤ) :=
    congrArg Nat.cast (P.incidence v a)
  have adj (a : Fin 7) : Module.finrank ℂ ((P.e a).rep ⟶ (X i)ᘁ ⊗ X j) =
      categoryTable ℂ P.e i a j :=
    congrArg (fun m => m (P.e a) (P.e j)) (fusionMatrix_rightDual ℂ (X i))
  have g : (T ((X i)ᘁ ⊗ X j)) (P.y 0) (P.y 0) = (if i = j then 1 else 0) + B i j := by
    unfold T
    rw [moduleActionMatrix_tensor ℂ P.odd.semisimple, moduleActionMatrix_rightDual ℂ P.odd.semisimple,
      Matrix.mul_apply, ← P.y.sum_comp]
    simp only [Matrix.transpose_apply]
    exact (Finset.sum_congr rfl (fun k _ =>
      congrArg₂ Int.mul (incidence i k) (incidence j k))).trans (gram i j)
  let t := categoryTable ℂ P.e
  have law := categoryTable_laws ℂ P.e
  rw [← P.unit,P.e.symm_apply_apply] at law
  have eval : (T ((X i)ᘁ ⊗ X j)) (P.y 0) (P.y 0) =
      (if i = j then 1 else 0) + (t i 2 j : ℤ) := by
    unfold T
    rw [moduleActionMatrix_expand ℂ, ← P.e.sum_comp]
    simp only [Matrix.sum_apply,Matrix.smul_apply,adj]
    simp only [zsmul_eq_mul,Int.cast_id]
    change ∑ a, (t i a j : ℤ) * T (X a) (P.y 0) (P.y 0) = _
    simp only [incidence,t]
    norm_num [Fin.sum_univ_succ,graph,law.rightUnit]
  exact add_left_cancel (eval.symm.trans g)

/-- Two explicit principal simples have noncommuting classes. -/
theorem noncommuting :
    GrothendieckRing.of (P.e 3).rep * GrothendieckRing.of (P.e 6).rep ≠
    GrothendieckRing.of (P.e 6).rep * GrothendieckRing.of (P.e 3).rep := by
  let := SimpleClass.fintype ℂ A.carrier
  have law := categoryTable_laws ℂ P.e
  rw [← P.unit,P.e.symm_apply_apply] at law
  intro h
  rw [← GrothendieckRing.of_tensor,← GrothendieckRing.of_tensor] at h
  apply obstruction _ law (column P)
  intro i
  have e := congrArg (fun z => GrothendieckRing.coordinates ℂ z (P.e i)) h
  rw [GrothendieckRing.coordinates_hom ℂ (IsMultifusionCategory.semisimple (k := ℂ)),
    GrothendieckRing.coordinates_hom ℂ (IsMultifusionCategory.semisimple (k := ℂ))] at e
  exact Int.ofNat_injective e

include P in
/-- The principal graph alone forces the rank-seven noncommutative case. -/
theorem seven : NoncommutativeSeven A.carrier :=
  ⟨P.rank,_,_,P.noncommuting⟩

end CatLib.MoritaClassification.Principal
