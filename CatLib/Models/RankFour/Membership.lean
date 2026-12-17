/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:39:02 +08:00
-/
module

public import CatLib.Models.RankFour.Catalog
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv

/-! # Recognition of a Table 1 model as a based Grothendieck ring -/

@[expose] public section
namespace CatLib.RankFour.Model
open CategoryTheory

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- A row of Table 1 represents the category if its integral regular ring
is isomorphic to the Grothendieck ring by an isomorphism carrying its
distinguished basis bijectively to the classes of simple objects. -/
def Represents (m : Model) (C : Type*) [Category* C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] : Prop :=
  Nonempty (Categorification m.table_laws.basedRingData ℂ C)

/-- Comparing multiplication tables in any numbering suffices to identify
the actual Grothendieck ring, with its basis of simple classes. -/
theorem represents_iff (m : Model) (e : Fin 4 ≃ SimpleClass C) :
    m.Represents C ↔ m.table.Isomorphic (categoryTable ℂ e) := by
  let := FusionCategory.ofExisting ℂ C
  exact categorification_iff_isomorphic ℂ e m.table_laws

/-- The based isomorphism class determines the Table 1 row uniquely. -/
theorem unique_of_represents (e : Fin 4 ≃ SimpleClass C) {m : Model} (hm : m.Represents C) :
    ∃! n : Model, n.Represents C := by
  refine ⟨m,hm,fun n hn => ?_⟩
  obtain ⟨p,hp⟩ := (m.represents_iff e).mp hm
  obtain ⟨q,hq⟩ := (n.represents_iff e).mp hn
  apply eq_of_table_isomorphic
  refine ⟨q.trans p.symm,fun i j k => ?_⟩
  simpa using (hq i j k).trans (by simpa using (hp (p.symm (q i)) (p.symm (q j)) (p.symm (q k))).symm)

end CatLib.RankFour.Model
