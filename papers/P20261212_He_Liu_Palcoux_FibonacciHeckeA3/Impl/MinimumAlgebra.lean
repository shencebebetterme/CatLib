/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.ActionClassification
public import CatLib.FusionCategory.IndecomposablePresentation
public import CatLib.FusionCategory.Dimension.GoldenModule
public import CatLib.TensorCategory.Module.FusionInternalHom
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Parabolic
public import CatLib.FusionCategory.Finiteness.Functors
public import CatLib.TensorCategory.Module.AlgebraTensor

/-! # Internal ends and the parabolic actions in §6

The diagonal of the action matrices determines the underlying object of
the internal end. We reconstruct the module category from that algebra,
so lifting a row of Theorem 6.1 is equivalent to finding a separable
multiplication on its displayed object. In the two singleton parabolic
rows the carriers are the unit and `𝟙 ⊞ [13]`.
-/

@[expose] public section
noncomputable section

namespace CatLib.MoritaClassification.Actions

open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom Limits
open scoped Classical MonoidalLeftAction

attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

universe u v
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C]
    {M N : Type*} [Category.{v} M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    [Category.{v} N] [Abelian N] [Linear ℂ N]
    [MonoidalLeftAction C N] [LinearModuleCategory C N ℂ]

/-- Identify a representing object `H = [m,m]` by the diagonal multiplicities
of any numbering of the simples of the acting category. -/
theorem internal_end_iso {ι : Type*} (e : ι ≃ SimpleClass C)
    (ss : ∀ x : M, IsFiniteSemisimple x) (m : SimpleClass M) {H : C}
    (h : ModuleInternalHom C m.rep m.rep H) (B : C)
    (diag : ∀ i, Module.finrank ℂ (m.rep ⟶ (e i).rep ⊙ₗ m.rep) =
      Module.finrank ℂ ((e i).rep ⟶ B)) : Nonempty (H ≅ B) := by
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Functor.additive_of_preserves_binary_products (actionRight C m.rep)
  refine ⟨(IsMultifusionCategory.semisimple (k := ℂ) H).isoOfHomDimensions ℂ
    (IsMultifusionCategory.semisimple (k := ℂ) B) ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [(actingHomLinearEquiv ℂ h (e j).rep).finrank_eq, ← (ss _).finrank_simple_swap ℂ m, diag]

variable (e : Fin 24 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass ℂ)
    (sd : ∀ c, ((e (generator c)).rep)ᘁ ≅ (e (generator c)).rep)
    (fusion : ∀ v c j, categoryTable ℂ e v (generator c) j = rank24.N c v j)

section Lift

/-- An indecomposable semisimple module category whose three action matrices
are those of `r`, in some common ordering of the simple classes. -/
def Model.HasLift (r : Model) : Prop :=
  ∃ (P : Type (max u v)) (_ : Category.{v} P) (_ : Abelian P) (_ : Linear ℂ P)
    (_ : FiniteAbelianCategory ℂ P) (_ : MonoidalLeftAction C P) (_ : LinearModuleCategory C P ℂ),
    (∀ Y : P, IsFiniteSemisimple Y) ∧ IsIndecomposableSemisimpleAction (C := C) (M := P) ∧
    ∃ f : Fin r.rank ≃ SimpleClass P, ∀ c i j,
      moduleActionMatrix ℂ (e (generator c)).rep (f i) (f j) = (r.triple.N c i j : ℤ)

include unit sd fusion in
/-- The underlying object of the algebra in the presentation of a lift is
forced by the action on simple classes. -/
theorem Model.presentation_of_lift [Fintype (SimpleClass M)]
    (ss : ∀ x : M, IsFiniteSemisimple x)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (r : Model) (f : Fin r.rank ≃ SimpleClass M)
    (hf : ∀ c i j, moduleActionMatrix ℂ (e (generator c)).rep (f i) (f j) =
      (r.triple.N c i j : ℤ)) :
    ∃ A : Mon C, IsSeparableAlgebraObject A.X ∧ Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1 ∧
      GoldenRatio.HasMultiplicities e r.profile A.X ∧
      ∃ E : ModuleEquivalence C M (RightModules A.X), E.toFunctor.Linear ℂ := by
  let m := f r.root
  let u : (e 0).rep ≅ 𝟙_ C :=
    eqToIso (congrArg SimpleClass.rep unit) ≪≫ fusionUnitClassRepIso ℂ
  have diag := (r.diagonal_iff_action ℂ e u sd fusion ss irr m).mpr ⟨f, rfl, hf⟩
  let h (x : M) := fusionWitness (C := C) ℂ m.rep x
  let E := reconstructionFromSimple ss irr m h
  refine ⟨endAlgebra (h m.rep), separable_endAlgebra ℂ h ss,
    CanonicalAlgebra.connected_internalEnd ℂ (h m.rep), ?_, E,
    ModuleFunctor.linearOfAction ℂ E.toModuleFunctor⟩
  intro i
  let : (actionRight C m.rep).Additive := Functor.additive_of_preserves_binary_products _
  change Module.finrank ℂ ((e i).rep ⟶ fusionObject ℂ m.rep m.rep) = _
  rw [(actingHomLinearEquiv ℂ (h m.rep) (e i).rep).finrank_eq,
    ← (ss _).finrank_simple_swap ℂ m]
  exact diag i

include unit sd fusion in
/-- A triple lifts precisely when the displayed internal end supports a
connected separable multiplication. Both directions concern actual actions. -/
theorem Model.hasLift_iff (r : Model) :
    r.HasLift e ↔ GoldenRatio.HasAlgebra e r.profile := by
  constructor
  · rintro ⟨P, cat, ab, lin, fin, act, lm, ss, irr, f, hf⟩
    let := SimpleClass.fintype ℂ P
    obtain ⟨A, sep, conn, obj, _⟩ := r.presentation_of_lift e unit sd fusion ss irr f hf
    exact ⟨A, sep, conn, obj⟩
  · rintro ⟨A, sep, conn, obj⟩
    have u : (e 0).rep ≅ 𝟙_ C :=
      eqToIso (congrArg SimpleClass.rep unit) ≪≫ fusionUnitClassRepIso ℂ
    exact ⟨RightModules A.X, inferInstance, inferInstance, inferInstance,
      RightModules.finiteAbelian ℂ A, inferInstance, inferInstance,
      RightModules.semisimple_of_fusion ℂ sep,
      RightModules.indecomposable_of_separable_of_finrank_one ℂ A.X sep conn,
      Model.action_of_algebra ℂ e u sd fusion r A sep obj⟩

include unit sd fusion in
/-- The criterion with a fixed carrier object. Its unit multiplicity gives
connectedness automatically. -/
theorem Model.hasLift_iff_carrier (r : Model) (B : C)
    (mult : GoldenRatio.HasMultiplicities e r.profile B) :
    r.HasLift e ↔ ∃ A : Mon C, IsSeparableAlgebraObject A.X ∧ Nonempty (A.X ≅ B) := by
  rw [r.hasLift_iff e unit sd fusion]
  constructor
  · rintro ⟨A, sep, _, obj⟩
    let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := ℂ)
    refine ⟨A, sep, ⟨(IsMultifusionCategory.semisimple (k := ℂ) A.X).isoOfHomDimensions ℂ
      (IsMultifusionCategory.semisimple (k := ℂ) B) ?_⟩⟩
    intro i
    obtain ⟨j, rfl⟩ := e.surjective i
    exact (obj j).trans (mult j).symm
  · rintro ⟨A, sep, ⟨f⟩⟩
    let u : (e 0).rep ≅ 𝟙_ C :=
      eqToIso (congrArg SimpleClass.rep unit) ≪≫ fusionUnitClassRepIso ℂ
    exact ⟨A, sep, (Linear.homCongr ℂ u.symm f).finrank_eq.trans ((mult 0).trans r.profile_unit),
      fun i => (Linear.homCongr ℂ (Iso.refl (e i).rep) f).finrank_eq.trans (mult i)⟩

end Lift

section Minimum

variable [FiniteAbelianCategory ℂ M] [Fintype (SimpleClass M)]
    (sm : ∀ x : M, IsFiniteSemisimple x)
    (im : IsIndecomposableSemisimpleAction (C := C) (M := M))

/-- A minimum simple and its family of representing objects `[m,x]`, with
`[m,m]` isomorphic to the prescribed carrier `B`. -/
def HasMinimumEnd (C M : Type*) [Category.{v} C] [FusionCategory ℂ C]
    [Category.{v} M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M ℂ] (B : C) : Prop :=
  ∃ m : SimpleClass M, (∃ d : M → ℝ, IsModuleFPDimension (C := C) ℂ d ∧
    ∀ i : SimpleClass M, d m.rep ≤ d i.rep) ∧
    ∃ H : M → C, Nonempty (∀ x, ModuleInternalHom C m.rep x (H x)) ∧ Nonempty (H m.rep ≅ B)

include unit sd fusion sm im in
/-- If all rows of rank `n` have the multiplicities of `B`, then every action
of rank `n` has a minimum simple with internal end `B`. -/
theorem minimum_end_of_rank {n : ℕ} (pos : 0 < n)
    (rank : Fintype.card (SimpleClass M) = n) (B : C)
    (profile : ∀ r : Model, r.rank = n → ∀ i, r.profile i = Module.finrank ℂ ((e i).rep ⟶ B)) :
    HasMinimumEnd C M B := by
  let : Nonempty (SimpleClass M) := Fintype.card_pos_iff.mp (rank.symm ▸ pos)
  obtain ⟨d, ⟨hd, _⟩, _⟩ := existsUnique_moduleFPDimension ℂ im sm
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ
    (fun i : SimpleClass M => d i.rep) Finset.univ_nonempty
  have low (i : SimpleClass M) := hm i (Finset.mem_univ i)
  obtain ⟨r, diag, f, _⟩ := classify_minimum ℂ e unit sd fusion sm im hd m low
  have hr : r.rank = n := (Fintype.card_fin _).symm.trans ((Fintype.card_congr f).trans rank)
  let h (x : M) := fusionWitness (C := C) ℂ m.rep x
  exact ⟨m, ⟨d, hd, low⟩, fusionObject ℂ m.rep, ⟨h⟩,
    internal_end_iso e sm m (h m.rep) B fun i => (diag i).trans (profile r hr i)⟩

include unit in
private theorem mult_unit (i : Fin 24) :
    Module.finrank ℂ ((e i).rep ⟶ 𝟙_ C) = if i = 0 then 1 else 0 := by
  let u : (e 0).rep ≅ 𝟙_ C :=
    eqToIso (congrArg SimpleClass.rep unit) ≪≫ fusionUnitClassRepIso ℂ
  rw [← (Linear.homCongr ℂ (Iso.refl (e i).rep) u).finrank_eq, simpleClass_hom_finrank]
  simp

include unit in
/-- Label 5 is the commuting product of the endpoint generators. -/
theorem mult_endpoint :
    GoldenRatio.HasMultiplicities e Model.r12.profile ((𝟙_ C) ⊞ (e 5).rep) := by
  intro i
  have p : ∀ j : Fin 24, Model.r12.profile j =
      (if j = 0 then 1 else 0) + (if j = 5 then 1 else 0) := by decide +kernel
  have add := (homToBiconeEquiv ℂ (BinaryBiproduct.bicone (𝟙_ C) (e 5).rep)
    biprod.total (e i).rep).finrank_eq.trans (Module.finrank_prod ..)
  rw [p, add, mult_unit e unit, simpleClass_hom_finrank]
  simp

include unit sd fusion in
/-- A rank-12 lift exists exactly when the endpoint carrier admits a
separable multiplication. -/
theorem hasLift_twelve_iff :
    Model.r12.HasLift e ↔
      ∃ A : Mon C, IsSeparableAlgebraObject A.X ∧ Nonempty (A.X ≅ (𝟙_ C) ⊞ (e 5).rep) :=
  Model.r12.hasLift_iff_carrier e unit sd fusion _ (mult_endpoint e unit)

include unit sd fusion in
/-- The unit algebra realizes the rank-24 action. -/
theorem hasLift_twenty_four : Model.r24.HasLift e := by
  have mult : GoldenRatio.HasMultiplicities e Model.r24.profile (𝟙_ C) := by
    intro i
    rw [mult_unit e unit]
    revert i
    decide +kernel
  exact (Model.r24.hasLift_iff_carrier e unit sd fusion _ mult).mpr
    ⟨Mon.trivial C, isSeparable_tensorUnit, ⟨Iso.refl _⟩⟩

include unit sd fusion sm im in
/-- The endpoint-parabolic row has internal end `𝟙 ⊞ [13]`. -/
theorem minimum_end_twelve (rank : Fintype.card (SimpleClass M) = 12) :
    HasMinimumEnd C M ((𝟙_ C) ⊞ (e 5).rep) := by
  refine minimum_end_of_rank e unit sd fusion sm im (by decide) rank _ ?_
  intro r hr i
  have eq : r = .r12 := (show ∀ s : Model, s.rank = 12 → s = .r12 from by
    intro s; cases s <;> decide) _ hr
  subst r
  exact (mult_endpoint e unit i).symm

include unit sd fusion sm im in
/-- The regular row has internal end `𝟙`. -/
theorem minimum_end_twenty_four (rank : Fintype.card (SimpleClass M) = 24) :
    HasMinimumEnd C M (𝟙_ C) := by
  refine minimum_end_of_rank e unit sd fusion sm im (by decide) rank _ ?_
  intro r hr i
  rw [mult_unit e unit]
  revert i hr
  cases r <;> decide +kernel

include unit sd fusion sm im in
/-- Every indecomposable rank-24 action is the regular action. -/
theorem regular_of_rank_twenty_four (rank : Fintype.card (SimpleClass M) = 24) :
    Nonempty (ModuleEquivalence C M C) := by
  obtain ⟨m, _, H, ⟨hm⟩, ⟨a⟩⟩ := minimum_end_twenty_four e unit sd fusion sm im rank
  exact rank24_regular sm im m hm a

include unit sd fusion sm im in
/-- Rank detects the regular module category. -/
theorem rank_twenty_four_iff_regular :
    Fintype.card (SimpleClass M) = 24 ↔ Nonempty (ModuleEquivalence C M C) := by
  refine ⟨regular_of_rank_twenty_four e unit sd fusion sm im, ?_⟩
  rintro ⟨F⟩
  exact (Fintype.card_congr ((SimpleClass.equivOfEquivalence F.toFunctor.asEquivalence).trans
    e.symm)).trans (Fintype.card_fin _)

variable [FiniteAbelianCategory ℂ N] [Fintype (SimpleClass N)]
    (sn : ∀ y : N, IsFiniteSemisimple y)
    (inn : IsIndecomposableSemisimpleAction (C := C) (M := N))

include unit sd fusion sm im sn inn in
/-- Uniqueness up to module equivalence of the rank-12 action. -/
theorem equivalent_of_rank_twelve (rm : Fintype.card (SimpleClass M) = 12)
    (rn : Fintype.card (SimpleClass N) = 12) : Nonempty (ModuleEquivalence C M N) := by
  obtain ⟨m, _, H, ⟨hm⟩, ⟨a⟩⟩ := minimum_end_twelve e unit sd fusion sm im rm
  obtain ⟨n, _, K, ⟨hn⟩, ⟨b⟩⟩ := minimum_end_twelve e unit sd fusion sn inn rn
  exact rank12_unique e unit fusion sm sn im inn m n hm hn a b

include unit sd fusion sm im sn inn in
/-- Uniqueness up to module equivalence of the rank-24 action. -/
theorem equivalent_of_rank_twenty_four (rm : Fintype.card (SimpleClass M) = 24)
    (rn : Fintype.card (SimpleClass N) = 24) : Nonempty (ModuleEquivalence C M N) := by
  obtain ⟨m, _, H, ⟨hm⟩, ⟨a⟩⟩ := minimum_end_twenty_four e unit sd fusion sm im rm
  obtain ⟨n, _, K, ⟨hn⟩, ⟨b⟩⟩ := minimum_end_twenty_four e unit sd fusion sn inn rn
  exact rank24_unique sm sn im inn m n hm hn a b

end Minimum

end CatLib.MoritaClassification.Actions
