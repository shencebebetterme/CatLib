/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:38:43 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Gram

/-! # Adjoints of maps between orthogonal projective frames -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor.Frame
open CategoryTheory Category ModuleEilenbergWatts
open scoped ModuleCat Matrix
set_option backward.isDefEq.respectTransparency false
variable {N : Type} [CStarAlgebra N] {X Y Z : ModuleCat.{0} N}
    (D : Frame X) (E : Frame Y) (L : Frame Z)

def entries (f : X ⟶ Y) : Matrix (Fin D.size) (Fin E.size) N :=
  Matrix.of fun i j => (D.q i ≫ f ≫ E.p j).hom 1

theorem entries_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    D.entries L (f ≫ g) = D.entries E f * E.entries L g := by
  ext i j
  rw [Matrix.mul_apply]
  apply (elementEquiv (regular N)).injective
  rw [map_sum]
  have eq {U V : ModuleCat.{0} N} (S : Frame U) (T : Frame V) (u : U ⟶ V) (a b) :
      elementEquiv (regular N) (S.entries T u a b) = S.q a ≫ u ≫ T.p b :=
    (elementEquiv (regular N)).apply_symm_apply _
  have prod (a b : N) : elementEquiv (regular N) (a*b) =
      elementEquiv (regular N) a ≫ elementEquiv (regular N) b := mul_comp a b
  simp_rw [prod]
  simp only [eq,assoc,← Preadditive.comp_sum]
  simp_rw [← assoc (E.p _) (E.q _),← Preadditive.sum_comp,E.total,id_comp]

theorem entries_injective : Function.Injective (D.entries E) := by
  intro f g e
  have h (i j) : D.q i ≫ f ≫ E.p j = D.q i ≫ g ≫ E.p j :=
    ModuleCat.hom_ext (LinearMap.ext_ring (congrFun (congrFun e i) j))
  have u (i) : D.q i ≫ f = D.q i ≫ g := by
    simpa only [assoc,← Preadditive.comp_sum,E.total,comp_id] using
      Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => congrArg (· ≫ E.q j) (h i j))
  simpa only [← assoc,← Preadditive.sum_comp,D.total,id_comp] using
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => congrArg (D.p i ≫ ·) (u i))

def assemble (m : Matrix (Fin D.size) (Fin E.size) N) : X ⟶ Y :=
  ∑ i, ∑ j, D.p i ≫ mul (m i j) ≫ E.q j

theorem entries_assemble (m : Matrix (Fin D.size) (Fin E.size) N) :
    D.entries E (D.assemble E m) = D.entries D (𝟙 X) * m * E.entries E (𝟙 Y) := by
  ext a b
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [entries,Matrix.of_apply,assemble,id_comp,Preadditive.sum_comp,Preadditive.comp_sum,
    ModuleCat.hom_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ((E.q j ≫ E.p b).hom (((D.q a ≫ D.p i).hom 1) * m i j)) = _
  have h := ((E.q j ≫ E.p b).hom).map_smul ((D.q a ≫ D.p i).hom 1 * m i j) (1 : N)
  simpa only [smul_eq_mul,mul_one] using h

def Adj (f : X ⟶ Y) (g : Y ⟶ X) : Prop :=
  (D.entries E f)ᴴ = E.entries D g

theorem orthogonal_iff : D.Orthogonal ↔ D.Adj D (𝟙 X) (𝟙 X) := by
  constructor
  · intro h
    unfold Adj
    ext i j
    simpa only [entries,Matrix.conjTranspose_apply,Matrix.of_apply,id_comp] using h j i
  · intro h i j
    have e := congrFun (congrFun (show _ = _ from h) j) i
    simpa only [entries,Matrix.conjTranspose_apply,Matrix.of_apply,id_comp] using e

variable {D E L} {f : X ⟶ Y} {g : Y ⟶ X}

theorem Adj.comp (h : D.Adj E f g) {u : Y ⟶ Z} {v : Z ⟶ Y} (k : E.Adj L u v) :
    D.Adj L (f ≫ u) (v ≫ g) := by
  unfold Adj at *
  rw [entries_comp D E,entries_comp L E,Matrix.conjTranspose_mul,h,k]

theorem Adj.symm (h : D.Adj E f g) : E.Adj D g f := by
  unfold Adj at *
  rw [← h,Matrix.conjTranspose_conjTranspose]

theorem Adj.unique (h : D.Adj E f g) {g' : Y ⟶ X} (k : D.Adj E f g') : g = g' :=
  (E.entries_injective D) (Eq.trans (Eq.symm h) k)

theorem Orthogonal.adjoint (d : D.Orthogonal) (e : E.Orthogonal) (f : X ⟶ Y) :
    ∃ g, D.Adj E f g := by
  refine ⟨E.assemble D (D.entries E f)ᴴ,?_⟩
  have a := (D.orthogonal_iff.mp d)
  have b := (E.orthogonal_iff.mp e)
  unfold Adj at *
  rw [entries_assemble,← b,← a,← Matrix.conjTranspose_mul,← Matrix.conjTranspose_mul,
    ← entries_comp D E,← entries_comp D D,id_comp,comp_id]

variable {M : Type} [CStarAlgebra M] (P : Inclusion N M)

theorem Adj.positive (h : D.Adj E f g) (hf : f ≠ 0) : 0 < (trace P D (f ≫ g)).re := by
  let a := D.entries E f
  have t : (trace P D (f ≫ g)).re =
      ∑ i, ∑ j, (P.tr (a i j * star (a i j))).re := by
    change (∑ i, P.tr (D.entries D (f ≫ g) i i)).re = _
    unfold Adj at h
    simp only [entries_comp D E,← h,Matrix.mul_apply,Matrix.conjTranspose_apply,
      map_sum,Complex.re_sum,a]
  rw [t]
  by_contra! le
  refine hf (D.entries_injective E ?_)
  ext i j
  have z : a i j = 0 := by
    apply P.faithful
    refine le_antisymm (le_trans ?_ le) (P.positive _)
    exact le_trans (Finset.single_le_sum (f:=fun t => (P.tr (a i t * star (a i t))).re)
      (fun _ _ => P.positive _) (Finset.mem_univ j))
      (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => P.positive _)
        (Finset.mem_univ i))
  exact z.trans (by simp [entries])

include P in
theorem Adj.eq_zero (h : D.Adj E f g) (e : f ≫ g = 0) : f = 0 := by
  by_contra hf
  have t := h.positive P hf
  simp [e,trace,value] at t

end CatLib.Subfactor.Frame
