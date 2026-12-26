/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:53:06 +08:00
-/
module

public import CatLib.QuantumTopology.AbelianCohomology
public import CatLib.GroupTheory.AbelianTracePullback
public import CatLib.TensorCategory.AbelianCocycleCategory
public import CatLib.Models.GradedVec.Scalar.Simples
import CatLib.FusionCategory.Pointed.Braided.Realisation
import CatLib.FusionCategory.Pointed.Braided.Transport
import CatLib.Models.GradedVec.Scalar.CohomologousBraided
import CatLib.TensorCategory.SimpleGroup.Laws

/-! # Braided pushforwards with prescribed action on degrees

The grading groups and the field live in independent universes. Factoring
a functor into a gauge equivalence and a pushforward gives its full image,
including when several degrees coalesce.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory AbelianThreeCocycle
open CatLib.TensorCategory.VecG groupCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k G H : Type*} [Field k] [CommGroup G] [CommGroup H]
  (v : cocycles G kˣ) (w : cocycles H kˣ) (f : G →* H)

abbrev matrixGrading {k G : Type*} [Field k] [CommGroup G] (v : cocycles G kˣ) :=
  mulAbelianCocycles₃.toCocycle (abelianCocycles G kˣ v)

local notation "V" => CatLib.TensorCategory.VecG k (matrixGrading v)
local notation "W" => CatLib.TensorCategory.VecG k (matrixGrading w)
local notation "x" => single k (matrixGrading v)
local notation "y" => single k (matrixGrading w)

/-- The essential image consists exactly of the objects supported on the
image subgroup. Fullness and essential surjectivity can both be read off
from the prescribed map. -/
theorem pushforward_on_degrees (h : ∀ a, v.val.2 a a = w.val.2 (f a) (f a)) :
    ∃ (F : V ⥤ W) (_ : F.Additive) (_ : F.Linear k) (_ : F.Braided), F.Faithful ∧
      (∀ a, Nonempty (F.obj (x a) ≅ y (f a))) ∧
      (∀ Y, F.essImage Y ↔ ∀ i, Y.deg i ∈ Set.range f) ∧
      (F.Full ↔ Function.Injective f) ∧ (F.EssSurj ↔ Function.Surjective f) := by
  let ζ := abelianCocycles G kˣ v
  let η := abelianCocycles H kˣ w
  let θ := mulAbelianCocycles₃.comap f η
  obtain ⟨ψ,p,q⟩ := mulAbelianCocycles₃.exists_cochain_of_diag_eq (ζ := ζ) (ζ' := θ) h
  obtain ⟨E,b,⟨⟨a,l,_⟩,e⟩,s⟩ :=
    exists_isBraidedEquivalence_of_cohomologous (ζ := ζ) (ζ' := θ) ψ p q
  let φ : AbelianCocycleHom θ η :=
    { toMonoidHom := f, map_cocycle := fun _ _ _ => rfl, map_braid := fun _ _ => rfl }
  let P := pushforward φ.toCocycleHom
  let br : P.Braided := pushforward_braided φ
  let F := E ⋙ P
  have fixed (g) : Nonempty (F.obj (x g) ≅ y (f g)) := ⟨P.mapIso (s g).some⟩
  have support (Y : W) : F.essImage Y ↔ ∀ i, Y.deg i ∈ Set.range f := by
    rw [show F = E ⋙ P from rfl,Functor.essImage_comp_of_essSurj]
    exact essImage_pushforward_iff φ.toCocycleHom Y
  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,fixed,support,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro hf a b hab
    exact single_iso_iff.mp ⟨F.preimageIso ((fixed a).some ≪≫
      eqToIso (congrArg (y) hab) ≪≫ (fixed b).some.symm)⟩
  · intro hi
    let : P.Full := pushforward_full φ.toCocycleHom hi
    exact inferInstanceAs (E ⋙ P).Full
  · intro hs g
    exact (support (y g)).mp ⟨_,⟨F.objObjPreimageIso (y g)⟩⟩ PUnit.unit
  · intro hs
    exact ⟨fun Y => (support Y).mpr fun i => hs _⟩

/-- An arbitrary braided lift forces equality of abelian cohomology
classes after pullback. The lift need not be an equivalence. -/
theorem functor_on_delta_iff :
    (∃ (F : V ⥤ W) (_ : F.Additive) (_ : F.Linear k) (_ : F.Braided),
      ∀ a, Nonempty (F.obj (x a) ≅ y (f a))) ↔
    (QuotientGroup.mk v : Cohomology G kˣ) = pullClass f (QuotientGroup.mk w) := by
  rw [class_eq_pullClass_iff]
  constructor
  · rintro ⟨F,add,lin,br,m⟩ a
    have eq := (CatLib.TensorCategory.map_braiding_self_eq_smul F
      (braiding_single_self (abelianCocycles G kˣ v) a)).symm.trans
      (braiding_self_of_iso_single (abelianCocycles H kˣ w) (m a).some)
    have ne : 𝟙 (F.obj (x a) ⊗ F.obj (x a)) ≠ 0 := by
      intro h
      let i : F.obj (x a) ⊗ F.obj (x a) ≅ y (f a * f a) :=
        ((m a).some ⊗ᵢ (m a).some) ≪≫ (nonempty_single_tensor_single_iso _ _).some
      exact Simple.not_isZero _ (((Limits.IsZero.iff_id_eq_zero _).mpr h).of_iso i.symm)
    exact Units.ext (smul_left_injective k ne eq)
  · intro d
    obtain ⟨F,a,l,b,_,t,_⟩ := pushforward_on_degrees v w f d
    exact ⟨F,a,l,b,t⟩

end CatLib.QuantumTopology
