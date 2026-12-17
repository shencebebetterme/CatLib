/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:03:27 +08:00
-/
module

public import CatLib.RepresentationTheory.ProjectiveRightAction
public import CatLib.CategoryTheory.Abelian.Finite
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.LinearAlgebra.Basis.Basic

/-! # Simple constituents of an object with a projective basis of endomorphisms

If End(P) has a basis indexed by a group that multiplies up to scalars,
precomposition on Hom(P,X) gives a projective right action. A simple
quotient X gives an irreducible action, and the action determines X.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
variable {k G C : Type*} [Field k] [Group G] [Category* C] [Abelian C] [Linear k C]
  {α : G → G → kˣ} {P X Y : C}

/-- A basis with composition law in the endomorphism ring (the right
factor is applied first). -/
structure ProjectiveEndBasis (P : C) (α : G → G → kˣ) where
  basis : Module.Basis G k (P ⟶ P)
  one : basis 1 = 𝟙 P
  comp : ∀ x y, basis y ≫ basis x = (α x y : k) • basis (x*y)
  iso : ∀ x, IsIso (basis x)

namespace ProjectiveEndBasis
variable (b : ProjectiveEndBasis P α)

def representation (X : C) : ProjectiveRightAction α (P ⟶ X) where
  act x := by
    let := b.iso x
    exact Linear.homCongr k (asIso (b.basis x)).symm (Iso.refl X)
  one f := by
    change (b.basis 1 ≫ f) ≫ 𝟙 X = f
    rw [b.one, Category.id_comp, Category.comp_id]
  comp x y f := by
    change (b.basis y ≫ (b.basis x ≫ f) ≫ 𝟙 X) ≫ 𝟙 X =
      (α x y : k) • ((b.basis (x*y) ≫ f) ≫ 𝟙 X)
    simp only [Category.comp_id, ← Category.assoc, b.comp, Linear.smul_comp]

theorem act_apply (x : G) (f : P ⟶ X) :
    (b.representation X).act x f = b.basis x ≫ f := Category.comp_id _

theorem irreducible [Simple X] [Projective X] (nz : Nontrivial (P ⟶ X)) :
    (b.representation X).Irreducible := by
  refine ⟨nz,fun U stable => or_iff_not_imp_left.mpr fun ne => ?_⟩
  obtain ⟨f,hf,nf⟩ := U.ne_bot_iff.mp ne
  let := epi_of_nonzero_to_simple nf
  let s := Projective.factorThru (𝟙 X) f
  have e : s ≫ f = 𝟙 X := Projective.factorThru_comp ..
  have all (t : P ⟶ P) : t ≫ f ∈ U := by
    have h : t ∈ Submodule.span k (Set.range b.basis) := by rw [b.basis.span_eq]; trivial
    induction h using Submodule.span_induction with
    | mem t h =>
      obtain ⟨x,rfl⟩ := h
      rw [← act_apply]
      exact stable x f hf
    | zero => simp
    | add x y _ _ hx hy => rw [Preadditive.add_comp]; exact U.add_mem hx hy
    | smul a t _ ht => rw [Linear.smul_comp]; exact U.smul_mem a ht
  exact top_unique fun g _ => by simpa only [Category.assoc,e,Category.comp_id] using all (g ≫ s)

theorem intertwines (i : (b.representation X).IntertwiningEquiv (b.representation Y))
    (t : P ⟶ P) (f : P ⟶ X) : i.equiv (t ≫ f) = t ≫ i.equiv f := by
  have h : t ∈ Submodule.span k (Set.range b.basis) := by rw [b.basis.span_eq]; trivial
  induction h using Submodule.span_induction with
  | mem t h =>
    obtain ⟨x,rfl⟩ := h
    simpa only [act_apply] using i.comm x f
  | zero => simp
  | add x y _ _ hx hy => rw [Preadditive.add_comp,map_add,hx,hy,Preadditive.add_comp]
  | smul a t _ ht => rw [Linear.smul_comp,map_smul,ht,Linear.smul_comp]

theorem iso_of_intertwiner [Simple X] [Projective X] [Simple Y] (nz : Nontrivial (P ⟶ X))
    (i : (b.representation X).IntertwiningEquiv (b.representation Y)) : Nonempty (X ≅ Y) := by
  obtain ⟨f,nf⟩ := exists_ne (0 : P ⟶ X)
  let := epi_of_nonzero_to_simple nf
  let s := Projective.factorThru (𝟙 X) f
  have e : s ≫ f = 𝟙 X := Projective.factorThru_comp ..
  have ne : s ≫ i.equiv f ≠ 0 := by
    intro z
    have t := b.intertwines i (f ≫ s) f
    rw [Category.assoc,e,Category.comp_id,Category.assoc,z,comp_zero] at t
    exact nf (i.equiv.map_eq_zero_iff.mp t)
  let := isIso_of_hom_simple ne
  exact ⟨asIso (s ≫ i.equiv f)⟩

variable {V : Type*} [AddCommGroup V] [Module k V] (r : ProjectiveRightAction α V)

/-- Extend the orbit map on the projective basis linearly to the regular module. -/
def orbitMap (v : V) : (P ⟶ P) →ₗ[k] V :=
  b.basis.constr k (fun x => r.act x v)

theorem orbitMap_comp (v : V) (y : G) (t : P ⟶ P) :
    b.orbitMap r v (b.basis y ≫ t) = r.act y (b.orbitMap r v t) := by
  have h : t ∈ Submodule.span k (Set.range b.basis) := by rw [b.basis.span_eq]; trivial
  induction h using Submodule.span_induction with
  | mem t h =>
    obtain ⟨x,rfl⟩ := h
    rw [b.comp,map_smul,orbitMap,Module.Basis.constr_basis,Module.Basis.constr_basis,r.comp]
  | zero => simp
  | add x z _ _ hx hz => rw [Preadditive.comp_add,map_add,hx,hz,map_add,map_add]
  | smul a t _ ht => rw [Linear.comp_smul,map_smul,ht,map_smul,map_smul]

theorem orbitMap_one (v : V) : b.orbitMap r v (𝟙 P) = v := by
  rw [← b.one,orbitMap,Module.Basis.constr_basis,r.one]

/-- Every nonzero intertwiner between irreducibles is an equivalence. -/
theorem equivalence_of_nonzero {W : Type*} [AddCommGroup W] [Module k W]
    (s : ProjectiveRightAction α W) (hr : r.Irreducible) (hs : s.Irreducible)
    (f : V →ₗ[k] W) (eq : ∀ x v, f (r.act x v) = s.act x (f v))
    (v : V) (nz : f v ≠ 0) : Nonempty (r.IntertwiningEquiv s) := by
  have inj : LinearMap.ker f = ⊥ := by
    refine (hr.2 _ ?_).resolve_right (fun h => nz (LinearMap.mem_ker.mp (h ▸ Submodule.mem_top)))
    intro x w hw
    rw [LinearMap.mem_ker,eq,LinearMap.mem_ker.mp hw,map_zero]
  have surj : LinearMap.range f = ⊤ := by
    refine (hs.2 _ ?_).resolve_left (fun h => nz ((Submodule.mem_bot k).mp ?_))
    · rintro x _ ⟨w,rfl⟩
      exact ⟨_,eq x w⟩
    · rw [← h]
      exact ⟨v,rfl⟩
  exact ⟨⟨LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp inj,
    LinearMap.range_eq_top.mp surj⟩,eq⟩⟩

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Every irreducible action occurs. A nonzero vector induces a quotient
of the regular action, and some simple summand of P survives this quotient. -/
theorem exists_simple (ss : IsFiniteSemisimple P)
    (proj : ∀ X : C, Simple X → Projective X) (irr : r.Irreducible) :
    ∃ (X : C) (_ : Simple X), Nonempty ((b.representation X).IntertwiningEquiv r) := by
  classical
  let := irr.1
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨n,A,s,⟨e⟩⟩ := ss
  let p (i : Fin n) := e.hom ≫ biproduct.π A i
  let j (i : Fin n) := biproduct.ι A i ≫ e.inv
  have total : ∑ i, p i ≫ j i = 𝟙 P := by
    have t (i : Fin n) : p i ≫ j i = e.hom ≫ (biproduct.π A i ≫ biproduct.ι A i) ≫ e.inv := by
      simp only [p,j,Category.assoc]
    simp only [t,← Preadditive.comp_sum]
    rw [← Preadditive.sum_comp,biproduct.total,Category.id_comp,Iso.hom_inv_id]
  have some : ∃ i, b.orbitMap r v (p i ≫ j i) ≠ 0 := by
    by_contra! h
    apply hv
    rw [← b.orbitMap_one r v, ← total, map_sum]
    exact Finset.sum_eq_zero fun i _ => h i
  obtain ⟨i,hi⟩ := some
  let := s i
  let := proj (A i) (s i)
  let L : (P ⟶ A i) →ₗ[k] (P ⟶ P) :=
    { toFun := fun f => f ≫ j i
      map_add' := fun f g => Preadditive.add_comp ..
      map_smul' := fun a f => Linear.smul_comp .. }
  have nz : p i ≠ 0 := fun z => hi (by rw [z,zero_comp,map_zero])
  refine ⟨A i,s i,equivalence_of_nonzero _ r (b.irreducible ⟨⟨_,_,nz⟩⟩) irr
    ((b.orbitMap r v).comp L) ?_ (p i) hi⟩
  intro x f
  change b.orbitMap r v ((b.representation (A i)).act x f ≫ j i) =
    r.act x (b.orbitMap r v (f ≫ j i))
  rw [act_apply, Category.assoc, orbitMap_comp]

/-- Irreducible actions correspond to the simple labels seen by P.
The statement uses uniqueness of the label and allows arbitrary vector spaces. -/
theorem existsUnique_label (ss : IsFiniteSemisimple P)
    (proj : ∀ X : C, Simple X → Projective X) (irr : r.Irreducible) :
    ∃! i : SimpleClass C, Nonempty ((b.representation i.rep).IntertwiningEquiv r) := by
  obtain ⟨X,s,⟨e⟩⟩ := b.exists_simple r ss proj irr
  let i := SimpleClass.of X
  let f : (b.representation i.rep).IntertwiningEquiv (b.representation X) :=
    { equiv := Linear.homCongr k (Iso.refl P) (SimpleClass.repOfIso X)
      comm x v := by
        rw [act_apply,act_apply]
        simp [Linear.homCongr_apply] }
  refine ⟨i,⟨f.trans e⟩,?_⟩
  rintro j ⟨a⟩
  let := proj j.rep inferInstance
  have nz : Nontrivial (P ⟶ j.rep) := a.equiv.toEquiv.nontrivial_congr.mpr irr.1
  simpa using SimpleClass.of_eq_iff.mpr (b.iso_of_intertwiner nz (a.trans (f.trans e).symm))

end ProjectiveEndBasis
end CatLib
