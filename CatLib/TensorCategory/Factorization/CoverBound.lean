/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:39:53 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.OrbitQuotient
public import CatLib.TensorCategory.Factorization.Dimension

/-! # Comparing product covers and ambient covers -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace FiniteFactorization.Disjoint

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]

variable (d : Disjoint (k := k) i j)

/-- The inclusion of simple pairs in the ambient simple spectrum. -/
def labels (d : Disjoint (k := k) i j) : SimpleClass A × SimpleClass C ↪ SimpleClass B := by
  let (X : A) (Y : C) [Simple X] [Simple Y] := d.simple_pair X Y
  refine ⟨fun p => SimpleClass.of (i.obj p.1.rep ⊗ j.obj p.2.rep), ?_⟩
  intro p q eq
  obtain ⟨u⟩ := SimpleClass.of_eq_iff.mp eq
  obtain ⟨a,b⟩ := unique_pair d (f := u.hom)
    (fun z => id_nonzero (i.obj p.1.rep ⊗ j.obj p.2.rep) (by simpa [z] using u.hom_inv_id.symm))
  exact Prod.ext (by simpa using SimpleClass.of_eq_iff.mpr a)
    (by simpa using SimpleClass.of_eq_iff.mpr b)

def repIso (p : SimpleClass A × SimpleClass C) :
    (d.labels p).rep ≅ i.obj p.1.rep ⊗ j.obj p.2.rep := by
  let := d.simple_pair p.1.rep p.2.rep
  exact SimpleClass.repOfIso (i.obj p.1.rep ⊗ j.obj p.2.rep)

include d

theorem pair_top {X P : A} {Y Q : C} [Simple X] [Simple Y]
    {p : P ⟶ X} {q : Q ⟶ Y} (a : IsProjectiveCover p) (b : IsProjectiveCover q)
    (s : SimpleClass B) (f : i.obj P ⊗ j.obj Q ⟶ s.rep) :
    ∃ g, (i.map p ⊗ₘ j.map q) ≫ g = f := by
  let := a.epi
  let := b.epi
  let := TensorFunctor.colimits k (F := i)
  let := TensorFunctor.colimits k (F := j)
  let := MultiringCategory.epi_tensorHom k (i.map p) (j.map q)
  by_cases z : f = 0
  · exact ⟨0,by rw [comp_zero,z]⟩
  obtain ⟨U,V,su,sv,g,ng⟩ := simple_probe (k := k) f z
  let := d.simple_pair U V
  let := isIso_of_hom_simple ng
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := Linear.leftComp k s.rep (i.map p ⊗ₘ j.map q)) ?_).mp
    (fun _ _ eq => (cancel_epi (i.map p ⊗ₘ j.map q)).mp eq) f
  rw [← (Linear.homCongr k (Iso.refl (i.obj X ⊗ j.obj Y)) (asIso g)).finrank_eq,
    ← (Linear.homCongr k (Iso.refl (i.obj P ⊗ j.obj Q)) (asIso g)).finrank_eq,
    d.rank_pair,d.rank_pair,(a.homToSimpleEquiv k U).finrank_eq,(b.homToSimpleEquiv k V).finrank_eq]


/-- Every projective lying over a simple pair maps onto the product of covers. -/
theorem cover_quotient {X P : A} {Y Q : C} [Simple X] [Simple Y]
    {p : P ⟶ X} {q : Q ⟶ Y} (a : IsProjectiveCover p) (b : IsProjectiveCover q)
    {T : B} [Projective T] (e : T ⟶ i.obj X ⊗ j.obj Y) [Epi e] :
    ∃ f : T ⟶ i.obj P ⊗ j.obj Q, Epi f := by
  let := a.epi
  let := b.epi
  let := TensorFunctor.colimits k (F := i)
  let := TensorFunctor.colimits k (F := j)
  let w := i.map p ⊗ₘ j.map q
  have : Epi w := MultiringCategory.epi_tensorHom k _ _
  let f := Projective.factorThru e w
  have eq : f ≫ w = e := Projective.factorThru_comp ..
  have : Epi (f ≫ w) := eq.symm ▸ inferInstanceAs (Epi e)
  refine ⟨f,?_⟩
  apply epi_of_injective_precomp_simple f (LocallyFinite.finite_length (k := k) _)
  intro s u v h
  obtain ⟨r,rfl⟩ := d.pair_top a b s u
  obtain ⟨t,rfl⟩ := d.pair_top a b s v
  have same : r = t := (cancel_epi (f ≫ w)).mp (by simpa only [Category.assoc] using h)
  rw [same]

local notation "P" => SimpleProjectiveCovers.choose k A
local notation "Q" => SimpleProjectiveCovers.choose k C
local notation "R" => SimpleProjectiveCovers.choose k B

theorem cover_epi (a : SimpleClass A × SimpleClass C) :
    ∃ f : (R).obj (d.labels a) ⟶ i.obj ((P).obj a.1) ⊗ j.obj ((Q).obj a.2), Epi f := by
  have := ((R).isCover (d.labels a)).projective
  have := ((R).isCover (d.labels a)).epi
  exact d.cover_quotient ((P).isCover a.1) ((Q).isCover a.2)
    ((R).π (d.labels a) ≫ (d.repIso a).hom)

end FiniteFactorization.Disjoint
end CatLib
