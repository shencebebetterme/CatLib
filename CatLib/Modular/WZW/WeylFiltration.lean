/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:53:29 +08:00
-/
module

public import CatLib.Modular.WZW.TiltingHighest
public import CatLib.Modular.WZW.AlcoveSemisimple
public import CatLib.HopfAlgebra.Quantum.TensorCyclic
public import CatLib.TensorCategory.Duality.Simplicity

/-! # Weyl and dual Weyl filtrations in the type-one category

A Weyl module is characterized by its universal property among finite
type-one modules with a homogeneous highest vector. The target of this
universal property has no level bound. In the open alcove the orbit of
any such vector is simple, even inside a nonsemisimple module. This gives
the two filtrations for all level-bounded objects and, in particular,
for every surviving indecomposable of the generated tensor category.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory Limits QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ}
local notation "D" => t.quantumDatum k

/-- A cyclic, universal highest-weight module in the finite type-one category.
The generator is subject to all divided-power highest-weight relations. -/
def IsWeylModule (X : t.TypeOneModules k) : Prop :=
  ∃ (a : Fin t.rank → ℕ) (x : X.obj.obj.V), GradedHighest a X.obj x ∧
    (∀ u : X.obj.obj.V, ∃ r, X.obj.obj.ρ r x = u) ∧
    ∀ (Y : t.TypeOneModules k) (y : Y.obj.obj.V), GradedHighest a Y.obj y →
      ∃! f : X ⟶ Y, f.hom.val.hom.hom x = y

/-- A finite filtration by short exact sequences with prescribed successive quotients. -/
inductive WeylFiltration (P : ObjectProperty (t.TypeOneModules k)) :
    ObjectProperty (t.TypeOneModules k)
  | zero {X} (h : IsZero X) : WeylFiltration P X
  | snoc (S : ShortComplex (t.TypeOneModules k)) (h : S.ShortExact)
      (q : P S.X₃) (prev : WeylFiltration P S.X₁) : WeylFiltration P S.X₂

/-- Both filtrations are on the original representation. In CatLib's conventions
the right dual of a left representation uses the antipode. -/
def HasBothWeylFiltrations (X : t.TypeOneModules k) : Prop :=
  WeylFiltration IsWeylModule X ∧ WeylFiltration
    (fun U => ∃ V : t.TypeOneModules k, IsWeylModule V ∧ Nonempty (U ≅ Vᘁ)) X

variable {X : t.TypeOneModules k} {x : X.obj.obj.V}

/-- In the open alcove a cyclic highest module cannot have a second summand.
The top component of any element of its orbit is a multiple of the generator. -/
private theorem simple_cyclic (a : Weight t k) (hx : GradedHighest a.val X.obj x)
    (cyc : ∀ u : X.obj.obj.V, ∃ r, X.obj.obj.ρ r x = u) : Simple X := by
  have b : LevelBound X := by
    intro i
    obtain ⟨r,hr⟩ := cyc (X.obj.p.basis i)
    obtain ⟨f,hf,e⟩ := a.negative_action hx.toBoundedHighest r
    by_contra! hb
    have le : t.signedLevel a.degree ≤ k := by
      change t.signedLevel (fun i => (a.val i : ℤ)) ≤ k
      rw [t.signedLevel_cast]
      exact Int.ofNat_le.mpr a.property
    have z := a.proj_above_level hx hf _ (le.trans_lt hb)
    rw [e,hr,WeightBasis.proj_basis,ite_eq_left rfl] at z
    exact X.obj.p.basis.ne_zero i z
  obtain ⟨n,V,s,⟨e⟩⟩ := b.semisimple
  obtain ⟨i,hi⟩ := Weight.exists_projection_ne hx.ne_zero V e
  let p := e.hom ≫ biproduct.π V i
  let j := biproduct.ι V i ≫ e.inv
  have jp : j ≫ p = 𝟙 _ := by simp [p,j]
  let u := (p ≫ j).hom.val.hom.hom x
  obtain ⟨r,hr⟩ := cyc u
  obtain ⟨c,hc⟩ := a.exists_topCoefficient r
  have ec : u = c • x := by
    have eq := hc X.obj x hx
    rw [hr,show u = _ from rfl,proj_map,show X.obj.p.proj a.degree x = x from hx.proj] at eq
    exact eq
  have one : c = 1 := by
    apply smul_left_injective ℂ hi
    change c • p.hom.val.hom.hom x = 1 • p.hom.val.hom.hom x
    rw [← map_smul,← ec,one_smul]
    exact congrArg (fun f : X ⟶ V i => f.hom.val.hom.hom x)
      (show (p ≫ j) ≫ p = p by rw [Category.assoc,jp,Category.comp_id])
  have pj : p ≫ j = 𝟙 X := by
    apply (typeOne (D)).ι.map_injective
    exact WeightModule.hom_ext_of_cyclic _ _ cyc (by rw [one,one_smul] at ec; exact ec)
  let iso : X ≅ V i := ⟨p,j,pj,jp⟩
  exact Simple.of_iso iso

/-- Any nonzero highest vector with an alcove label generates a simple submodule. -/
theorem simple_highest_orbit (a : Weight t k) (hx : GradedHighest a.val X.obj x) :
    Simple (X.obj.orbit hx.proj).toWeightModule := by
  let S := X.obj.orbit hx.proj
  let Y : t.TypeOneModules k :=
    ⟨S.toWeightModule, WeightModule.HasIntegralWeights.of_mono X.property S.inclusion⟩
  let z : Y.obj.obj.V := (⟨x,1,by simp⟩ : S.space)
  have hz : GradedHighest a.val Y.obj z :=
    GradedHighest.of_injective S.inclusion (fun _ _ e => Subtype.ext e) hx
  have : Simple Y := simple_cyclic (X := Y) a hz (by
    intro v
    obtain ⟨r,e⟩ := (show S.space from v).property
    exact ⟨r,Subtype.ext e⟩)
  exact simple_underlying Y

/-- Simplicity in the alcove implies the unrestricted highest-vector universal property. -/
theorem LevelBound.weyl [Simple X] (b : LevelBound X) : IsWeylModule X := by
  obtain ⟨a,x,hx,_⟩ := (BoundedAbove.of_levelBound b).highest
  have : Simple X.obj := simple_underlying X
  have cyc := X.obj.cyclic hx.proj hx.ne_zero
  refine ⟨a.val,x,hx,cyc,fun Y y hy => ?_⟩
  let S := Y.obj.orbit hy.proj
  have : Simple S.toWeightModule := simple_highest_orbit a hy
  let z : S.toWeightModule.obj.V := (⟨y,1,by simp⟩ : S.space)
  have hz : GradedHighest a.val S.toWeightModule z :=
    GradedHighest.of_injective S.inclusion (fun _ _ e => Subtype.ext e) hy
  obtain ⟨f,hf,_⟩ := a.existsUnique_topMap hx hz cyc
  let g : X ⟶ Y := (typeOne (D)).homMk (f ≫ S.inclusion)
  have eq : g.hom.val.hom.hom x = y := congrArg (fun v : S.space => v.val) hf
  refine ⟨g,eq,fun q hq => ?_⟩
  apply (typeOne (D)).ι.map_injective
  exact WeightModule.hom_ext_of_cyclic _ _ cyc (hq.trans eq.symm)

theorem LevelBound.bothFiltrations (b : LevelBound X) : HasBothWeylFiltrations X := by
  obtain ⟨s⟩ := LocallyFinite.finite_length ℂ X
  induction s with
  | zero h => exact ⟨.zero h,.zero h⟩
  | snoc S hs simple _ ih =>
    have := hs.mono_f
    have := hs.epi_g
    have B := b.of_epi S.g
    have d : LevelBound (S.X₃ᘁ) := (BoundedAbove.of_levelBound B).dual
    have := simple_rightDual_of_simple ℂ S.X₃
    have := ih (b.of_mono S.f)
    exact ⟨.snoc S hs B.weyl this.1, .snoc S hs
      ⟨_,d.weyl,⟨(t.typeOnePivotal k).iso.app S.X₃⟩⟩ this.2⟩

theorem LongestAction.survivor_bothFiltrations {h : t.LongestAction k}
    {Y : h.AlcoveTensors} (d : Indecomposable Y) (hn : (h.alcoveRibbon.trace (𝟙 Y)).asHom ≠ 0) :
    HasBothWeylFiltrations Y.obj.obj.obj :=
  ((alcoveTensor_dim_ne_zero_iff ((h.alcoveTensor_indecomposable_iff Y).mp d)).mp hn).bothFiltrations

end CatLib.WZW.DynkinType
