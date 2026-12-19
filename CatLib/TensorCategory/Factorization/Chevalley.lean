/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:41:29 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.SemisimpleSubcategory

/-! # Exact factorization of semisimple subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 690000
universe l v
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]

open IsTensorSubcategory
abbrev semisimpleObjects (D : Type*) [Category* D] [Abelian D] : ObjectProperty D :=
  IsFiniteSemisimple

local notation "SA" => semisimpleObjects A
local notation "SB" => semisimpleObjects B
local notation "SC" => semisimpleObjects C

variable (i) in
theorem preserves_semisimple (X : A) : (SA) X → (SB) (i.obj X) :=
  (Exact.semisimple_image (k := k) i X).mpr

/-- Basak–Gelaki, Corollary 3.13(5). The restricted embeddings exhibit
the full semisimple subcategory of the ambient category as an exact
factorization of fusion categories. -/
theorem Exact.semisimple_factorization (h : Exact (k := k) i j)
    (a : HasChevalleyProperty (C := A)) (c : HasChevalleyProperty (C := C)) :
    let b := h.chevalley.mpr ⟨a,c⟩
    letI := isMonoidal a
    letI := isMonoidal b
    letI := isMonoidal c
    letI : FiniteTensorCategory k (SA).FullSubcategory := finiteTensorCategory k a
    letI : FiniteTensorCategory k (SB).FullSubcategory := finiteTensorCategory k b
    letI : FiniteTensorCategory k (SC).FullSubcategory := finiteTensorCategory k c
    letI := rigidCategory a
    letI := rigidCategory b
    letI := rigidCategory c
    let f := restrict i (preserves_semisimple (k := k) i)
    let g := restrict j (preserves_semisimple (k := k) j)
    IsFusionCategory k (SA).FullSubcategory ∧ IsFusionCategory k (SC).FullSubcategory ∧
      IsFusionCategory k (SB).FullSubcategory ∧ IsTensorFunctor k f ∧ IsTensorFunctor k g ∧
      Exact (k := k) f g := by
  let b := h.chevalley.mpr ⟨a,c⟩
  let := isMonoidal a
  let := isMonoidal b
  let := isMonoidal c
  let := finiteTensorCategory k a
  let := finiteTensorCategory k b
  let := finiteTensorCategory k c
  let f := restrict i (preserves_semisimple (k := k) i)
  let g := restrict j (preserves_semisimple (k := k) j)
  let := isTensorFunctor_inclusion k b
  let := preservesFiniteLimits_ι b
  have ss := fusion_of_semisimple (k := k) b (fun _ t => t)
  refine ⟨fusion_of_semisimple (k := k) a (fun _ t => t),
    fusion_of_semisimple (k := k) c (fun _ t => t),ss,
    restrictTensor i b a _,restrictTensor j b c _,?_,?_,?_⟩
  · rintro Z ⟨X,⟨u⟩⟩ ⟨Y,⟨v⟩⟩
    obtain ⟨n,⟨e⟩⟩ := h.disjoint Z.obj ⟨X.obj,⟨(SB).ι.mapIso u⟩⟩
      ⟨Y.obj,⟨(SB).ι.mapIso v⟩⟩
    exact ⟨n,⟨(SB).ι.preimageIso (e ≪≫
      ((SB).ι.mapBiproduct (fun _ : Fin n => 𝟙_ (SB).FullSubcategory)).symm)⟩⟩
  · intro X _ Y _ Z
    exact projective_of_semisimple ss.semisimple _
  · intro z
    let := IsTensorFunctor.simple_obj_of_full k (SB).ι z.rep
    obtain ⟨X,Y,sx,sy,⟨e⟩⟩ := h.decompose ((SB).ι.obj z.rep)
    let U : (SA).FullSubcategory := ⟨X,IsFiniteSemisimple.of_simple X⟩
    let V : (SC).FullSubcategory := ⟨Y,IsFiniteSemisimple.of_simple Y⟩
    let u : z.rep ≅ f.obj U ⊗ g.obj V := (SB).ι.preimageIso e
    exact ⟨U,V,_,u.hom,𝟙 _,inferInstance,inferInstance⟩

end CatLib.FiniteFactorization
