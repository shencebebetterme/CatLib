/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Existence
public import CatLib.FusionCategory.ModuleComponent

/-! # The algebra defining induction from a parabolic

The orbit through a chosen simple in the restriction of a module category
has a natural internal end. Reconstruction realizes the orbit as the right
modules over this algebra. Its inclusion into the ambient category retains
precisely the diagonal multiplicities of the simple on the parabolic.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Representatives
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom Limits
open Frobenius.Local Actions
open scoped MonoidalLeftAction Classical CatLib.SerreSubcategory
attribute [local instance] ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {C M : Type} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [Category.{0} M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
  [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
  (E : ClosedSimpleClasses ℂ C) (ss : ∀ x : M, IsFiniteSemisimple x)
  (s : SimpleClass M)

def members : Set (SimpleClass M) :=
  let := RestrictAction.action E.property.ι M
  simpleActionOrbit E.Category s

omit [FiniteAbelianCategory ℂ M] in
include ss in
theorem mem_iff (t : SimpleClass M) :
    t ∈ members E s ↔ ∃ i : SimpleClass C, E.mem i ∧
      Module.finrank ℂ (t.rep ⟶ i.rep ⊙ₗ s.rep) ≠ 0 := by
  let := RestrictAction.action E.property.ι M
  constructor
  · rintro ⟨X,f,hf⟩
    obtain ⟨n,v,⟨e⟩⟩ := (IsMultifusionCategory.semisimple (k := ℂ) X.obj).exists_rep_decomposition
    let F := actionRight C s.rep
    let : F.Additive := Functor.additive_of_preserves_binary_products _
    let q := F.mapIso e ≪≫ F.mapBiproduct (fun j => (v j).rep)
    by_contra miss
    have hz : q.inv ≫ f = 0 := by
      apply biproduct.hom_ext'
      intro j
      rw [comp_zero]
      by_contra ne
      apply miss
      refine ⟨v j,simpleSupport.mem_of_decomposition {i | E.mem i} X.property v e j,?_⟩
      rw [(ss _).finrank_simple_swap ℂ t]
      exact Nat.ne_of_gt (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,ne⟩)
    have z : f = 0 := (cancel_epi q.inv).mp (by rw [hz, comp_zero])
    exact id_nonzero t.rep ((cancel_epi f).mp (by rw [z, zero_comp, zero_comp]))
  · rintro ⟨i,hi,nonzero⟩
    rw [(ss _).finrank_simple_swap ℂ t] at nonzero
    obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nonzero)
    exact ⟨⟨i.rep,(E.simple_rep i).mpr hi⟩,f,epi_of_nonzero_to_simple hf⟩

include ss in
theorem orbit_algebra :
    ∃ A : Mon E.Category, IsSeparableAlgebraObject A.X ∧
      Module.finrank ℂ (𝟙_ E.Category ⟶ A.X) = 1 ∧
      Nat.card (SimpleClass (RightModules A.X)) = Nat.card ↥(members E s) ∧
      ∀ i : SimpleClass C, Module.finrank ℂ (i.rep ⟶ (E.property.ι.mapMon.obj A).X) =
        if E.mem i then Module.finrank ℂ (s.rep ⟶ i.rep ⊙ₗ s.rep) else 0 := by
  let := RestrictAction.action E.property.ι M
  let := restriction_linear (M := M) E
  let O := simpleActionOrbit E.Category s
  let P := simpleSupport O
  let (j : SimpleClass M) : Projective j.rep := projective_of_semisimple ss _
  let := simpleSupport.finiteAbelian O ℂ ss
  let := simpleActionOrbit.action (C := E.Category) ss s
  let := simpleActionOrbit.linearModuleCategory ℂ (V := E.Category) ss s
  have sem := simpleSupport.semisimple O ss
  have irr := simpleActionOrbit.indecomposable (C := E.Category) ss s
  let j := (simpleSupport.simpleEquiv O).symm ⟨s,simpleActionOrbit.refl s⟩
  let := simpleSupport.simple_underlying O j.rep
  have eq : SimpleClass.of j.rep.obj = s := congrArg Subtype.val
    ((simpleSupport.simpleEquiv O).apply_symm_apply ⟨s,simpleActionOrbit.refl s⟩)
  let u := (SimpleClass.repOfIso j.rep.obj).symm ≪≫ eqToIso (congrArg SimpleClass.rep eq)
  let a (Y : P.FullSubcategory) := fusionWitness (C := C) ℂ j.rep.obj Y.obj
  let b (Y : P.FullSubcategory) := projectedHom E P
    ((simpleActionOrbit.stable (C := E.Category) ss s).action_closed ss) (J := j.rep) (K := Y) (a Y)
  let F := reconstructionFromSimple sem irr j b
  refine ⟨endAlgebra (b j.rep),separable_endAlgebra ℂ b sem,
    CanonicalAlgebra.connected_internalEnd ℂ (b j.rep),?_,?_⟩
  · exact (Nat.card_congr (SimpleClass.equivOfEquivalence F.toFunctor.asEquivalence.symm)).trans
      (Nat.card_congr (simpleSupport.simpleEquiv O))
  intro i
  let : (actionRight C j.rep.obj).Additive := Functor.additive_of_preserves_binary_products _
  change Module.finrank ℂ (i.rep ⟶ (E.supportedPart (fusionObject ℂ j.rep.obj j.rep.obj)).obj) = _
  let w : i.rep ⊙ₗ j.rep.obj ≅ i.rep ⊙ₗ s.rep := (actionLeft M i.rep).mapIso u
  rw [supported_part_multiplicity, (actingHomLinearEquiv ℂ (a j.rep) i.rep).finrank_eq,
    (Linear.homCongr ℂ w u).finrank_eq,
    ← (ss _).finrank_simple_swap ℂ s]

/-- Simple labels in the component of the minimum upon restriction. -/
def labels (p : Pair) (r : Model) : Finset (Fin r.rank) :=
  Finset.univ.filter fun j => ∃ i : Fin 24, i ∈ p.labels ∧
    r.triple.paths (word i) j r.root ≠ 0

omit [FiniteAbelianCategory ℂ M] in
include ss in
theorem orbit_size (p : Pair) (r : Model) (e : Fin 24 ≃ SimpleClass C)
    (mem : ∀ i, E.mem (e i) ↔ i ∈ p.labels) (g : Fin r.rank ≃ SimpleClass M)
    (act : ∀ i j, Module.finrank ℂ ((g j).rep ⟶ (e i).rep ⊙ₗ (g r.root).rep) =
      r.triple.paths (word i) j r.root) :
    Nat.card ↥(members E (g r.root)) = (labels p r).card := by
  have q (j : Fin r.rank) : j ∈ labels p r ↔ g j ∈ members E (g r.root) := by
    rw [mem_iff E ss, ← e.exists_congr_right]
    simp only [labels, Finset.mem_filter, Finset.mem_univ, true_and, mem, act]
  exact (Nat.card_congr (g.subtypeEquiv q).symm).trans
    (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))

theorem restricted_sizes :
    (labels .first .r2).card = 2 ∧ (labels .last .r2).card = 2 ∧
    (labels .ends .r2).card = 2 ∧ (labels .first .r4).card = 4 ∧
    (labels .last .r4).card = 4 := by decide +kernel

end CatLib.MoritaClassification.Representatives
