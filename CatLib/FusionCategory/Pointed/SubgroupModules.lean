module

public import CatLib.FusionCategory.Pointed.ModuleCosets
public import CatLib.Models.GradedVec.Twist.SubgroupRegular

/-! # Semisimplicity and indecomposability of twisted subgroup modules

The free module k_g ⊗ A is the translate of the regular module by k_g.
When the regular module is simple, these translates are simple projectives.
Every simple is among them by the free-forgetful adjunction.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction Classical
universe u
variable {k G : Type u} [Field k] [Group G] (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω)
local notation "T" => TwistedGradedVec ω hω
variable (A : TwistedGradedVec ω hω) [MonObj A]
local notation "R" => RightModules.regular A
local notation "F" => Monad.free (rightModuleMonad A)
local notation "L" => homogeneousLine ω hω
variable [reg : Simple (RightModules.regular A)]

/-- A map from the free module k_g ⊗ A to Y is specified by the image of
its degree-g generator, an arbitrary element of the fibre Y_g. -/
def freeLineHomEquiv (g : G) (Y : RightModules A) : ((F).obj (L g) ⟶ Y) ≃ Y.A.obj.obj ⟨g⟩ :=
  ((rightModuleMonad A).adj.homEquiv (L g) Y).trans (GradedVec.fromLineEquiv Y.A g)

include reg in
/-- The free module on k_g is simple whenever the regular module is simple. -/
theorem simple_freeLine (g : G) : Simple ((F).obj (L g)) := by
  let := (isTensorInvertible_of_groupFamily (homogeneousLine ω hω) (lineUnitIso ω hω)
    (GradedVec.lineTensorIso k) g).isEquivalence_actionLeft (RightModules A)
  exact simple_obj (actionLeft (RightModules A) (L g)) R

include reg in
/-- Every simple graded right module occurs as k_g ⊗ A, provided A_A is simple. -/
theorem exists_freeLine_iso (Y : RightModules A) [Simple Y] : ∃ g : G, Nonempty ((F).obj (L g) ≅ Y) := by
  have nz : ∃ g : G, Nontrivial (Y.A.obj.obj ⟨g⟩) := by
    by_contra! miss
    apply id_nonzero Y
    apply Monad.Algebra.Hom.ext
    apply ObjectProperty.hom_ext (GradedVec.IsFinite k G)
    apply NatTrans.ext
    funext ⟨g⟩
    apply ModuleCat.hom_ext
    ext x
    exact (miss g).elim _ _
  obtain ⟨g, hg⟩ := nz
  let q := freeLineHomEquiv ω hω A g Y
  let := q.nontrivial_congr.mpr hg
  obtain ⟨f, hf⟩ := exists_ne (0 : (F).obj (L g) ⟶ Y)
  let := simple_freeLine ω hω A g
  let := isIso_of_hom_simple hf
  exact ⟨g, ⟨asIso f⟩⟩

variable [Finite G]
include reg in
/-- If A_A is simple then every A-module is a finite direct sum of the free
lines k_g ⊗ A. Each simple is projective by free induction. -/
theorem semisimple_of_simple_regular (Y : RightModules A) : IsFiniteSemisimple Y := by
  apply semisimple_of_split_sequences _ (FusionCenter.finiteLength_of_faithful_exact k (rightModuleMonad A).forget Y)
  intro S hs h
  let := h
  obtain ⟨g, ⟨e⟩⟩ := exists_freeLine_iso ω hω A S.X₃
  let proj := (rightModuleMonad A).adj.map_projective (L g)
    (projective_of_semisimple (C := T) (IsMultifusionCategory.semisimple (k := k)) (L g))
  let := Projective.of_iso e proj
  exact ⟨hs.splittingOfProjective⟩

include reg in
/-- The simples form one G-orbit since each is a translate of A_A. -/
theorem indecomposable_of_simple_regular : IsIndecomposableSemisimpleAction (C := T) (M := RightModules A) := by
  let := simpleAction ω hω (RightModules A)
  let i := SimpleClass.of R
  have reach (j : SimpleClass (RightModules A)) : ∃ g : G, g • i = j := by
    obtain ⟨g, ⟨e⟩⟩ := exists_freeLine_iso ω hω A j.rep
    let q := simpleActionRep ω hω (RightModules A) g i ≪≫
      (actionLeft (RightModules A) (L g)).mapIso (SimpleClass.repOfIso R) ≪≫ e
    exact ⟨g, by simpa using SimpleClass.of_eq_iff.mpr ⟨q⟩⟩
  apply (indecomposable_iff_pretransitive ω hω (RightModules A) (semisimple_of_simple_regular ω hω A)).mpr
  constructor
  intro a b
  obtain ⟨g, rfl⟩ := reach a
  obtain ⟨h, rfl⟩ := reach b
  exact ⟨h*g⁻¹, by simp [mul_smul]⟩

end CatLib.TwistedGradedVec

namespace CatLib.GradedVec.SubgroupAlgebra
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  (hω : IsAssociatorCocycle ω) (H : Subgroup G) (ψ : H → H → kˣ)
  (hψ : IsSubgroupAlgebraCochain ω H ψ)
local notation "T" => TwistedGradedVec ω hω
local notation "A" => Mon.X (algebra H (Set.toFinite _) ψ hψ hω)
local notation "R" => RightModules.regular A

/-- For each admissible pair (H,ψ), Mod(k_ψ[H]) is semisimple and its
Vec_G^ω-action is indecomposable. -/
theorem semisimple_indecomposable :
    (∀ Y : RightModules A, IsFiniteSemisimple Y) ∧
      IsIndecomposableSemisimpleAction (C := T) (M := RightModules A) := by
  let : Simple R := simple_regular H (Set.toFinite _) ψ hω hψ
  exact ⟨TwistedGradedVec.semisimple_of_simple_regular ω hω A,
    TwistedGradedVec.indecomposable_of_simple_regular ω hω A⟩

set_option maxHeartbeats 700000 in
/-- In the module category of k_ψ[H], the regular simple has stabilizer exactly H.
Free induction identifies Hom(k_g · A,A) with the degree-g line of A. -/
theorem stabilizer_regular :
    letI := TwistedGradedVec.simpleAction ω hω (RightModules A)
    letI := simple_regular H (Set.toFinite _) ψ hω hψ
    MulAction.stabilizer G (SimpleClass.of R) = H := by
  let := TwistedGradedVec.simpleAction ω hω (RightModules A)
  let : Simple R := simple_regular H (Set.toFinite _) ψ hω hψ
  let i := SimpleClass.of R
  ext g
  change g • i = i ↔ g ∈ H
  let L := TwistedGradedVec.homogeneousLine ω hω g
  let F := (rightModuleMonad A).free
  let : Simple (F.obj L) := TwistedGradedVec.simple_freeLine ω hω A g
  let e : (g • i).rep ≅ F.obj L := TwistedGradedVec.simpleActionRep ω hω _ g i ≪≫
    (actionLeft (RightModules A) L).mapIso (SimpleClass.repOfIso R)
  let q : (F.obj L ⟶ R) ≃ (supportedLines k H (Set.toFinite _)).obj.obj ⟨g⟩ :=
    TwistedGradedVec.freeLineHomEquiv ω hω A g R
  have label : g • i = i ↔ Nontrivial (F.obj L ⟶ R) := by
    constructor
    · intro eq
      let t := e.symm ≪≫ eqToIso (congrArg SimpleClass.rep eq) ≪≫ SimpleClass.repOfIso R
      exact ⟨⟨t.hom, 0, (isIso_iff_nonzero t.hom).mp t.isIso_hom⟩⟩
    · intro h
      obtain ⟨f, hf⟩ := exists_ne (0 : F.obj L ⟶ R)
      let := isIso_of_hom_simple hf
      simpa [i] using SimpleClass.of_eq_iff.mpr ⟨e ≪≫ asIso f⟩
  rw [label, q.nontrivial_congr]
  change Nontrivial (PLift (g ∈ H) → k) ↔ g ∈ H
  constructor
  · intro h
    by_contra miss
    let : IsEmpty (PLift (g ∈ H)) := ⟨fun v => miss v.down⟩
    exact not_nontrivial_iff_subsingleton.mpr inferInstance h
  · intro hg
    let := (⟨⟨hg⟩⟩ : Nonempty (PLift (g ∈ H)))
    infer_instance

end CatLib.GradedVec.SubgroupAlgebra
