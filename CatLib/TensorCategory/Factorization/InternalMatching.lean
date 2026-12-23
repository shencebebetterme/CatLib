/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:57:15 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.CoverBound
public import CatLib.TensorCategory.Factorization.InternalProjectives

/-! # Simple objects and covers of the intrinsic product for disjoint factors -/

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


local notation "O" => products k i j
local notation "M" => pair k i j
include d

theorem internal_simple (X : A) (Y : C) [Simple X] [Simple Y] :
    Simple (M X Y) := by
  let : Simple ((O).ι.obj (M X Y)) := d.simple_pair X Y
  exact (O).ι.simple_of_simple_obj _

theorem internal_exhaust (s : SimpleClass (O).FullSubcategory) :
    ∃ x : SimpleClass A × SimpleClass C, Nonempty (M x.1.rep x.2.rep ≅ s.rep) := by
  obtain ⟨X,Y,p,ep⟩ := orbit_quotient k i j ((products_iff k i j _).mp s.rep.property)
  have nz : p ≠ 0 := by
    intro z
    apply id_nonzero s.rep
    apply (O).ι.map_injective
    rw [Functor.map_zero]
    exact (IsZero.of_epi_eq_zero p z).eq_zero_of_src _
  obtain ⟨U,V,su,sv,f,nf⟩ := simple_probe (k := k) p nz
  let := d.internal_simple U V
  let g : M U V ⟶ s.rep := (O).homMk f
  have ng : g ≠ 0 := fun h => nf (show (O).ι.map g = 0 by rw [h,Functor.map_zero])
  let := isIso_of_hom_simple ng
  let x := (SimpleClass.of U,SimpleClass.of V)
  let e : M x.1.rep x.2.rep ≅ M U V :=
    (O).isoMk (tensorIso (i.mapIso (SimpleClass.repOfIso U)) (j.mapIso (SimpleClass.repOfIso V)))
  exact ⟨x,⟨e ≪≫ asIso g⟩⟩

def internal_labels (d : Disjoint (k := k) i j) :
    SimpleClass A × SimpleClass C ≃ SimpleClass (O).FullSubcategory := by
  let (X : A) (Y : C) [Simple X] [Simple Y] := d.internal_simple X Y
  refine Equiv.ofBijective (fun p => SimpleClass.of (M p.1.rep p.2.rep)) ⟨?_,?_⟩
  · intro p q eq
    obtain ⟨u⟩ := SimpleClass.of_eq_iff.mp eq
    let := d.simple_pair p.1.rep p.2.rep
    let := d.simple_pair q.1.rep q.2.rep
    apply d.labels.injective
    exact SimpleClass.of_eq_iff.mpr ⟨(O).ι.mapIso u⟩
  intro s
  obtain ⟨p,e⟩ := d.internal_exhaust s
  exact ⟨p,(SimpleClass.of_eq_iff.mpr e).trans (SimpleClass.of_rep _)⟩

def internal_rep (p : SimpleClass A × SimpleClass C) :
    (d.internal_labels p).rep ≅ M p.1.rep p.2.rep := by
  let := d.internal_simple p.1.rep p.2.rep
  exact SimpleClass.repOfIso (M p.1.rep p.2.rep)

theorem internal_cover {X P : A} {Y Q : C} [Simple X] [Simple Y]
    {p : P ⟶ X} {q : Q ⟶ Y} (a : IsProjectiveCover p) (b : IsProjectiveCover q) :
    IsProjectiveCover ((O).homMk (i.map p ⊗ₘ j.map q) : M P Q ⟶ M X Y) := by
  let := a.projective
  let := b.projective
  let := a.epi
  let := b.epi
  let := TensorFunctor.colimits k (F := i)
  let := TensorFunctor.colimits k (F := j)
  let := pair_projective k i j P Q
  let w : M P Q ⟶ M X Y := (O).homMk (i.map p ⊗ₘ j.map q)
  have : Epi w := (O).ι.epi_of_epi_map (f := w) (MultiringCategory.epi_tensorHom k _ _)
  apply IsProjectiveCover.of_factors_to_simple k (p := w)
  intro s f
  obtain ⟨x,⟨e⟩⟩ := d.internal_exhaust s
  let : Simple ((O).ι.obj (M x.1.rep x.2.rep)) := d.simple_pair x.1.rep x.2.rep
  let : Simple ((O).ι.obj s.rep) := Simple.of_iso ((O).ι.mapIso e).symm
  let t := SimpleClass.of ((O).ι.obj s.rep)
  let u := SimpleClass.repOfIso ((O).ι.obj s.rep)
  obtain ⟨g,hg⟩ := d.pair_top a b t ((O).ι.map f ≫ u.inv)
  refine ⟨(O).homMk (g ≫ u.hom),(O).ι.map_injective ?_⟩
  rw [Functor.map_comp]
  change (i.map p ⊗ₘ j.map q) ≫ g ≫ u.hom = _
  rw [← Category.assoc,hg,Category.assoc,Iso.inv_hom_id,Category.comp_id]

end FiniteFactorization.Disjoint
end CatLib
