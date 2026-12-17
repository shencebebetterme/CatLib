/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:55:48 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Dimension
public import CatLib.RepresentationTheory.PartitionDiagram.YoungPolynomial
public import CatLib.RepresentationTheory.PartitionDiagram.MinimalAction

/-! # Categorical dimension under specialization to a finite symmetric group

For rows this is the matrix trace formula for diagram closure. On
arbitrary objects insert a finite resolution of the identity by rows
and use trace cyclicity on each component.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
variable (k : Type) [Field k] (n : ℕ)
local notation "G" => Equiv.Perm (Fin n)
local notation "F" => interpolate k n

def fdTrace (X : FDRep k (G)) : (X ⟶ X) →ₗ[k] k where
  toFun f := LinearMap.trace k X f.hom.hom.hom
  map_add' f g := (LinearMap.trace k X).map_add f.hom.hom.hom g.hom.hom.hom
  map_smul' c f := (LinearMap.trace k X).map_smul c f.hom.hom.hom

theorem fdTrace_cyclic {X Y : FDRep k (G)} (f : X ⟶ Y) (g : Y ⟶ X) :
    fdTrace k n X (f ≫ g) = fdTrace k n Y (g ≫ f) :=
  LinearMap.trace_comp_comm' f.hom.hom.hom g.hom.hom.hom

theorem fdTrace_id (X : FDRep k (G)) : fdTrace k n X (𝟙 X) = (Module.finrank k X : k) :=
  LinearMap.trace_id k X

theorem fdTrace_row {X : Row (n:k)} (f : (rows (n:k)).obj X ⟶ (rows (n:k)).obj X) :
    envelopeTrace _ f = fdTrace k n _ ((F).map f) := by
  obtain ⟨g,rfl⟩ := (rows (n:k)).map_surjective f
  rw [envelopeTrace_rows,trace_map]
  let e := interpolateRow k n X
  have ep : (F).map ((rows (n:k)).map g) =
      (e.hom ≫ (specialize k n).map g) ≫ e.inv := by
    rw [← interpolateRow_natural,Category.assoc,e.hom_inv_id,Category.comp_id]
  rw [ep,fdTrace_cyclic,e.inv_hom_id_assoc]
  exact close_trace n g

variable [CharZero k]

theorem dimension_specialize (V : DeligneRep (n:k)) :
    dimension V = (Module.finrank k ((F).obj V) : k) := by
  obtain ⟨a,b,h⟩ := row_resolution V
  rw [dimension_split (W := fun i => (rows (n:k)).obj (V.X.X i)) a b h,← fdTrace_id k n]
  have eq := congrArg (F).map h
  rw [Functor.map_sum,(F).map_id] at eq
  rw [← eq,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [fdTrace_row,(F).map_comp,(F).map_comp,fdTrace_cyclic]

end CatLib.PartitionDiagram
