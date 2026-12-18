/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:38:35 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.Hom
public import CatLib.CategoryTheory.Abelian.DeligneSimple
public import CatLib.CategoryTheory.Abelian.ProjectiveCoverSums
public import CatLib.TensorCategory.Exactness.TensorImages

/-! # Projective detection in the two-sided orbit of the tensor unit -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace FiniteFactorization

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]

/-- Exactness of the two-sided action, tested on exterior projectives. -/
def TwoSidedExact (i : A ⥤ B) (j : C ⥤ B) : Prop :=
  ∀ (P : A) [Projective P] (Q : C) [Projective Q] (Z : B), Projective ((i.obj P ⊗ Z) ⊗ j.obj Q)

/-- The two-sided orbit, closed under subquotients. -/
def Orbit (i : A ⥤ B) (j : C ⥤ B) (Z : B) : Prop :=
  ∃ X Y, IsSubquotientOf Z (i.obj X ⊗ j.obj Y)

omit [i.Full] [j.Full] [IsAlgClosed k] [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [FiniteTensorCategory k A] [FiniteTensorCategory k C] in
theorem TwoSidedExact.pair (h : TwoSidedExact (k := k) i j)
    (P : A) [Projective P] (Q : C) [Projective Q] : Projective (i.obj P ⊗ j.obj Q) :=
  Projective.of_iso (tensorIso (ρ_ _) (Iso.refl _)) (h P Q (𝟙_ B))

set_option maxHeartbeats 600000 in
omit [i.Full] [j.Full] [IsAlgClosed k] in
/-- Every subquotient of a pure tensor receives an epimorphism from a
pure tensor of projectives. Tensor on both sides by covers of the unit
and split the resulting inclusion using injectivity. -/
theorem TwoSidedExact.quotient (h : TwoSidedExact (k := k) i j)
    {Z : B} (z : Orbit (k := k) i j Z) :
    ∃ (P : A) (Q : C) (_ : Projective P) (_ : Projective Q) (p : i.obj P ⊗ j.obj Q ⟶ Z), Epi p := by
  obtain ⟨X,Y,U,m,p,hm,hp⟩ := z
  let := TensorFunctor.colimits k (F := i)
  let := TensorFunctor.colimits k (F := j)
  let P := Projective.over (𝟙_ A)
  let Q := Projective.over (𝟙_ C)
  let a : i.obj P ⟶ 𝟙_ B := i.map (Projective.π _) ≫ (Functor.Monoidal.εIso i).inv
  let b : j.obj Q ⟶ 𝟙_ B := j.map (Projective.π _) ≫ (Functor.Monoidal.εIso j).inv
  let T := tensorLeft (i.obj P) ⋙ tensorRight (j.obj Q)
  let : Projective (T.obj U) := h P Q U
  let := injective_of_projective (T.obj U)
  let : Mono (T.map m) := by
    let := MultiringCategory.mono_tensorHom k (𝟙 (i.obj P)) m
    change Mono ((i.obj P ◁ m) ▷ j.obj Q)
    simpa only [id_tensorHom,tensorHom_id] using
      MultiringCategory.mono_tensorHom k
        (𝟙 (i.obj P) ⊗ₘ m) (𝟙 (j.obj Q))
  let r : Retract (T.obj U) (T.obj (i.obj X ⊗ j.obj Y)) :=
    ⟨T.map m,Injective.factorThru (𝟙 _) (T.map m),Injective.comp_factorThru _ _⟩
  let e : i.obj (P ⊗ X) ⊗ j.obj (Y ⊗ Q) ≅ T.obj (i.obj X ⊗ j.obj Y) :=
    tensorIso (Functor.Monoidal.μIso i P X).symm (Functor.Monoidal.μIso j Y Q).symm ≪≫
      (α_ _ _ _).symm ≪≫ tensorIso (α_ _ _ _) (Iso.refl _)
  let u : i.obj P ⊗ U ⟶ U := (tensorRight U).map a ≫ (λ_ U).hom
  let v : U ⊗ j.obj Q ⟶ U := (tensorLeft U).map b ≫ (ρ_ U).hom
  let : Epi a := by unfold a; infer_instance
  let : Epi b := by unfold b; infer_instance
  let : Epi u := by unfold u; infer_instance
  let : Epi v := by unfold v; infer_instance
  let : Epi r.r := epi_of_epi_fac r.retract
  let : Epi ((tensorRight (j.obj Q)).map u) := by
    change Epi (u ▷ j.obj Q)
    simpa only [tensorHom_id] using MultiringCategory.epi_tensorHom k u (𝟙 (j.obj Q))
  exact ⟨_,_,projective_tensor_right P X,projective_tensor_left Y Q,
    e.hom ≫ r.r ≫ (tensorRight (j.obj Q)).map u ≫ v ≫ p,by infer_instance⟩

omit [i.Full] [j.Full] [IsAlgClosed k] in
theorem simple_probe {X : A} {Y : C} {Z : B} (p : i.obj X ⊗ j.obj Y ⟶ Z) (nz : p ≠ 0) :
    ∃ (U : A) (V : C) (_ : Simple U) (_ : Simple V) (f : i.obj U ⊗ j.obj V ⟶ Z), f ≠ 0 := by
  let := TensorFunctor.colimits k (F := i)
  let := TensorFunctor.colimits k (F := j)
  obtain ⟨U,hu,g,ng⟩ := (LocallyFinite.finite_length (k := k) X).exists_simple_map
    (i ⋙ tensorRight (j.obj Y)) p nz
  obtain ⟨V,hv,f,nf⟩ := (LocallyFinite.finite_length (k := k) Y).exists_simple_map
    (j ⋙ tensorLeft (i.obj U)) g ng
  exact ⟨U,V,hu,hv,f,nf⟩

variable (d : Disjoint (k := k) i j) (h : TwoSidedExact (k := k) i j)
include d

theorem unique_pair {X U : A} [Simple X] [Simple U] {Y V : C} [Simple Y] [Simple V]
    {f : i.obj X ⊗ j.obj Y ⟶ i.obj U ⊗ j.obj V} (nz : f ≠ 0) :
    Nonempty (X ≅ U) ∧ Nonempty (Y ≅ V) := by
  have r := Module.finrank_pos_iff_exists_ne_zero (R := k) |>.mpr ⟨f,nz⟩
  rw [d.rank_pair,finrank_hom_simple_simple k,finrank_hom_simple_simple k] at r
  split_ifs at r <;> simp_all

include h in
/-- Basak–Gelaki 3.6(1). A nonzero subobject admits a map from a simple
pair. By disjointness it must be the same pair and the composite spans
the endomorphisms. -/
theorem simple_pair (X : A) (Y : C) [Simple X] [Simple Y] :
    Simple (i.obj X ⊗ j.obj Y) := by
  have r : Module.finrank k (i.obj X ⊗ j.obj Y ⟶ i.obj X ⊗ j.obj Y) = 1 := by
    rw [d.rank_pair,finrank_endomorphism_simple_eq_one k,finrank_endomorphism_simple_eq_one k,one_mul]
  constructor
  intro W m mono
  constructor
  · intro iso z
    obtain ⟨f,nf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.zero_lt_one.trans_eq r.symm)
    exact nf ((IsZero.of_epi_eq_zero m z).eq_zero_of_src _)
  intro nz
  obtain ⟨P,Q,_,_,p,ep⟩ := h.quotient (Z := W) ⟨X,Y,W,m,𝟙 _,mono,inferInstance⟩
  obtain ⟨U,V,su,sv,f,nf⟩ := simple_probe (k := k) p
    (fun e => nz ((IsZero.of_epi_eq_zero p e).eq_zero_of_src m))
  obtain ⟨⟨a⟩,⟨b⟩⟩ := unique_pair d (f := f ≫ m)
    (fun e => nf ((cancel_mono m).mp (by rw [e,zero_comp])))
  let e := tensorIso (i.mapIso a) (j.mapIso b)
  have ne : e.inv ≫ f ≫ m ≠ 0 := by
    intro z
    apply nf
    apply (cancel_mono m).mp
    apply (cancel_epi e.inv).mp
    rw [z,zero_comp,comp_zero]
  obtain ⟨t,ht⟩ := exists_smul_eq_of_finrank_eq_one r ne (𝟙 _)
  have fac : (t • (e.inv ≫ f)) ≫ m = 𝟙 _ := by rw [Linear.smul_comp,Category.assoc,ht]
  let := epi_of_epi_fac fac
  exact isIso_of_mono_of_epi m

include h in
/-- Basak–Gelaki 3.6(2), with the canonical tensor of the two cover maps. -/
theorem cover_pair {X P : A} {Y Q : C} [Simple X] [Simple Y]
    {p : P ⟶ X} {q : Q ⟶ Y} (a : IsProjectiveCover p) (b : IsProjectiveCover q) :
    IsProjectiveCover (i.map p ⊗ₘ j.map q) := by
  let := a.projective
  let := b.projective
  let := a.epi
  let := b.epi
  let := TensorFunctor.colimits k (F := i)
  let := TensorFunctor.colimits k (F := j)
  let := MultiringCategory.epi_tensorHom k (i.map p) (j.map q)
  let := h.pair P Q
  apply IsProjectiveCover.of_factors_to_simple k
  intro s f
  by_cases z : f = 0
  · exact ⟨0,by rw [comp_zero,z]⟩
  obtain ⟨U,V,su,sv,g,ng⟩ := simple_probe (k := k) f z
  let := simple_pair d h U V
  let := isIso_of_hom_simple ng
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := Linear.leftComp k s.rep (i.map p ⊗ₘ j.map q)) ?_).mp
    (fun _ _ eq => (cancel_epi (i.map p ⊗ₘ j.map q)).mp eq) f
  rw [← (Linear.homCongr k (Iso.refl (i.obj X ⊗ j.obj Y)) (asIso g)).finrank_eq,
    ← (Linear.homCongr k (Iso.refl (i.obj P ⊗ j.obj Q)) (asIso g)).finrank_eq,
    d.rank_pair,d.rank_pair,(a.homToSimpleEquiv k U).finrank_eq,(b.homToSimpleEquiv k V).finrank_eq]

end FiniteFactorization
end CatLib
