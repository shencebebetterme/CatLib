/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:02:44 +08:00
-/
module

public import CatLib.FusionCategory.Connection.EdgeChange
public import CatLib.FusionCategory.FusionChannels.ActionGenerators

/-! # Identifying multiplicity-free actions along a linear equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.Connection
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open Category Limits ActionComparison
namespace Vertical
variable {I : Type*} [Fintype I] {R : I → I → Prop}
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Preadditive D] [Preadditive E]
    {V : I → C} {W : I → D} {X : C ⥤ C} {Y : D ⥤ D}
    (h : Vertical V X R) (l : Vertical W Y R)
    (A : C ⥤ E) [A.Additive] (B : D ⥤ E) [B.Additive]

theorem map_resolve (x : I) :
    ∑ j, A.map (h.out x j) ≫ A.map (h.into x j) = 𝟙 (A.obj (X.obj (V x))) := by
  simp only [← A.map_comp,← A.map_sum,h.resolve,A.map_id]

theorem map_into_ext (x : I) {Z : E} {f g : A.obj (X.obj (V x)) ⟶ Z}
    (p : ∀ j, A.map (h.into x j) ≫ f = A.map (h.into x j) ≫ g) : f = g := by
  rw [← id_comp f,← id_comp g,← h.map_resolve A x,Preadditive.sum_comp,Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [assoc,assoc,p]

theorem map_out_ext (x : I) {Z : E} {f g : Z ⟶ A.obj (X.obj (V x))}
    (p : ∀ j, f ≫ A.map (h.out x j) = g ≫ A.map (h.out x j)) : f = g := by
  rw [← comp_id f,← comp_id g,← h.map_resolve A x,Preadditive.comp_sum,Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← assoc,← assoc,p]

variable {k : Type*} [Field k] [Linear k C] [Linear k D]
    (b : Basis k V) (c : Basis k W)
    (e : ∀ i, A.obj (V i) ≅ B.obj (W i))

def assemble (x : I) : A.obj (X.obj (V x)) ⟶ B.obj (Y.obj (W x)) :=
  ∑ i, A.map (h.out x i) ≫ (e i).hom ≫ B.map (l.into x i)

omit [Linear k D] in
include b in
theorem assemble_into (x j : I) :
    A.map (h.into x j) ≫ assemble h l A B e x = (e j).hom ≫ B.map (l.into x j) := by
  by_cases edge : R x j
  · rw [assemble,Preadditive.comp_sum,Finset.sum_eq_single j]
    · rw [← A.map_comp_assoc,h.dual x j edge,A.map_id,id_comp]
    · intro i _ ne
      rw [← A.map_comp_assoc,b.orthogonal ne.symm (h.into x j ≫ h.out x i),A.map_zero,zero_comp]
    simp
  simp [(h.zero x j edge).1,(l.zero x j edge).1]

omit [Linear k C] in
include c in
theorem assemble_out (x j : I) :
    assemble h l A B e x ≫ B.map (l.out x j) = A.map (h.out x j) ≫ (e j).hom := by
  by_cases edge : R x j
  · rw [assemble,Preadditive.sum_comp,Finset.sum_eq_single j]
    · rw [assoc,assoc,← B.map_comp,l.dual x j edge,B.map_id,comp_id]
    · intro i _ ne
      rw [assoc,assoc,← B.map_comp,c.orthogonal ne (l.into x i ≫ l.out x j),B.map_zero,
        comp_zero,comp_zero]
    simp
  simp [(h.zero x j edge).2,(l.zero x j edge).2]

include b c in
theorem assemble_cancel (x : I) :
    assemble h l A B e x ≫ assemble l h B A (fun i => (e i).symm) x = 𝟙 _ := by
  apply h.map_into_ext A x
  intro j
  rw [← assoc,assemble_into h l A B b e,assoc,assemble_into l h B A c,Iso.symm_hom,
    Iso.hom_inv_id_assoc,comp_id]

include b c in
def assembleIso (x : I) : A.obj (X.obj (V x)) ≅ B.obj (Y.obj (W x)) where
  hom := assemble h l A B e x
  inv := assemble l h B A (fun i => (e i).symm) x
  hom_inv_id := assemble_cancel h l A B b c e x
  inv_hom_id := assemble_cancel l h B A c b (fun i => (e i).symm) x

end Vertical


end CatLib.Connection
