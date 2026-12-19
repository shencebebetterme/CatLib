/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:26:55 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralExchange

/-! # Classifying braidings by triples with exchange in the neutral center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type u} [Group G] (γ : FusionGrading k C G)
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] neutralFusionCategory
set_option maxHeartbeats 1200000
local notation "D" => γ.Component 1
variable {γ}
namespace Frame
variable (P : γ.Frame)
local notation "J" => γ.homogeneousInclusion
local notation "I" => ObjectProperty.ι (γ.component k C 1)

variable (r : P.Central)

set_option backward.isDefEq.respectTransparency false

variable [IsMulCommutative G]

/-- The three parameters of Galindo, Definition 5.3. -/
@[ext] structure CenterTables where
  lower : G → TensorIdentityAut (γ.Component 1)
  upper : G → TensorIdentityAut (γ.Component 1)
  exchange (g h : G) : P.centralFactor r g h ≅ P.centralFactor r h g

variable {P r}

def CenterTables.tables (s : P.CenterTables r) : P.Tables where
  lower := s.lower
  upper := s.upper
  exchange g h := (Center.forget (D)).mapIso (s.exchange g h)

omit [IsMulCommutative G] in
theorem CenterTables.tables_injective :
    Function.Injective (tables (P := P) (r := r)) := by
  intro s t h
  apply CenterTables.ext
  · exact congrArg Tables.lower h
  · exact congrArg Tables.upper h
  · funext g l
    apply Iso.ext
    apply Center.ext
    exact congrArg (fun a : P.Tables => (a.exchange g l).hom) h

def CenterTables.Coherent (c : BraidedCategory (D)) (s : P.CenterTables r) : Prop :=
  Tables.Coherent P r c s.tables

variable (P r)

def decodeCenter (b : BraidedCategory C) : P.CenterTables r where
  lower := (P.decode r b).lower
  upper := (P.decode r b).upper
  exchange := P.centralExchange r b

theorem decodeCenter_tables (b : BraidedCategory C) : (P.decodeCenter r b).tables = P.decode r b :=
  Tables.ext rfl rfl (funext fun g => funext (P.centralExchange_spec r b g))

/-- Theorem 5.4 with exchange in Z(D) and the homogeneous hexagon tests. -/
def centerClassification (c : BraidedCategory (D)) :
    {b : BraidedCategory C // γ.ExtendsNeutral c b} ≃
      {t : P.CenterTables r // t.Coherent c} where
  toFun b := ⟨P.decodeCenter r b.val, by
    unfold CenterTables.Coherent
    rw [P.decodeCenter_tables]
    exact (P.centralClassification r c b).property⟩
  invFun t := (P.centralClassification r c).symm ⟨t.val.tables,t.property⟩
  left_inv b := by
    apply (P.centralClassification r c).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (P.decodeCenter_tables r b.val)
  right_inv t := by
    apply Subtype.ext
    apply CenterTables.tables_injective
    rw [P.decodeCenter_tables]
    exact congrArg Subtype.val
      ((P.centralClassification r c).apply_symm_apply ⟨t.val.tables,t.property⟩)

end Frame

end CatLib.FusionGrading
