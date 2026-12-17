/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:55:58 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneGeneratorProbe
public import CatLib.CategoryTheory.Abelian.SemisimpleLength
public import CatLib.CategoryTheory.Abelian.DeligneHom
public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations
public import CatLib.FusionCategory.Grothendieck.FusionRules

/-! # Semisimplicity of a split semisimple Deligne product

In an abelian model of the product, exterior pairs of simples jointly detect
nonzero objects. Schur's lemma and the exterior Hom formula show that every
nonzero map between such pairs is invertible. Thus the simple objects are
precisely the exterior pairs, and each is projective.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory Limits
open scoped Classical TensorProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u v w t l
variable {k : Type l} [Field k]
    {C : Type u} {D : Type w} {E : Type t} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C D E)
local notation "J" => T.tensor.obj
variable (c : ∀ X : C, IsFiniteSemisimple X) (d : ∀ Y : D, IsFiniteSemisimple Y)

include c d in
/-- Some exterior pair of simple representatives maps nontrivially to each nonzero target. -/
theorem exists_simple_exterior_map {Z : E} (nz : ¬ IsZero Z) :
    ∃ (i : SimpleClass C) (j : SimpleClass D) (f : (J).obj (i.rep, j.rep) ⟶ Z), f ≠ 0 := by
  by_contra! h
  apply nz
  apply T.isZero_of_hom_from_exterior
  intro P Q f
  let F := Prod.sectL C Q ⋙ J
  let : F.Additive := T.tensor.additiveLeft Q
  apply Semisimple.map_ext_simple F (c P)
  intro i a
  let G := Prod.sectR i.rep D ⋙ J
  let : G.Additive := T.tensor.additiveRight i.rep
  apply Semisimple.map_ext_simple G (d Q)
  intro j b
  rw [comp_zero, comp_zero]
  exact h i j _

variable [IsAlgClosed k] [LocallyFinite k C] [LocallyFinite k D] [LocallyFinite k E]
    [EnoughProjectives C] [EnoughProjectives D] [EnoughProjectives E]

omit [LocallyFinite k E] in
/-- Exterior pairs of simple representatives have a line of maps on the
diagonal and a zero Hom space off the diagonal. -/
theorem simpleExterior_hom_finrank (i a : SimpleClass C) (j b : SimpleClass D) :
    Module.finrank k ((J).obj (i.rep,j.rep) ⟶ (J).obj (a.rep,b.rep)) =
      (if i = a then 1 else 0) * (if j = b then 1 else 0) := by
  rw [← (T.homEquiv i.rep a.rep j.rep b.rep).finrank_eq, Module.finrank_tensorProduct,
    simpleClass_hom_finrank k, simpleClass_hom_finrank k]

/-- Every nonzero map between exterior pairs of simple representatives is an isomorphism. -/
theorem isIso_of_nonzero_simpleExterior {i a : SimpleClass C} {j b : SimpleClass D}
    (f : (J).obj (i.rep,j.rep) ⟶ (J).obj (a.rep,b.rep)) (hf : f ≠ 0) : IsIso f := by
  classical
  let X := (J).obj (i.rep,j.rep)
  let : Nontrivial ((J).obj (i.rep,j.rep) ⟶ (J).obj (a.rep,b.rep)) := nontrivial_of_ne _ _ hf
  have dim := T.simpleExterior_hom_finrank i a j b
  have pos := Module.finrank_pos (R := k) (M := ((J).obj (i.rep,j.rep) ⟶ (J).obj (a.rep,b.rep)))
  have ia : i = a := by by_contra h; simp [h] at dim; omega
  have jb : j = b := by by_contra h; simp [h] at dim; omega
  subst a
  subst b
  simp at dim
  have ident : 𝟙 X ≠ 0 := fun eq => hf ((IsZero.iff_id_eq_zero X).2 eq |>.eq_zero_of_src f)
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 X) ident).mp dim f
  have nr : r ≠ 0 := by
    rintro rfl
    exact hf (by simpa using hr.symm)
  rw [← hr]
  exact ⟨r⁻¹ • 𝟙 X, by simp [X, Linear.comp_smul, smul_smul, nr],
    by simp [X, Linear.comp_smul, smul_smul, nr]⟩

include c d in
/-- A simple object of the product is isomorphic to an exterior pair of simples. -/
theorem exists_iso_simpleExterior (Z : E) [Simple Z] :
    ∃ (i : SimpleClass C) (j : SimpleClass D), Nonempty ((J).obj (i.rep,j.rep) ≅ Z) := by
  obtain ⟨i,j,f,hf⟩ := T.exists_simple_exterior_map c d (fun z => id_nonzero Z (z.eq_zero_of_src _))
  let : Epi f := epi_of_nonzero_to_simple hf
  have ker : IsZero (kernel f) := by
    by_contra hn
    obtain ⟨a,b,g,hg⟩ := T.exists_simple_exterior_map c d hn
    let t := g ≫ kernel.ι f
    have ht : t ≠ 0 := fun eq => hg ((cancel_mono (kernel.ι f)).mp (by simpa [t] using eq))
    let := T.isIso_of_nonzero_simpleExterior t ht
    exact hf ((cancel_epi t).mp (by simp [t]))
  let := Abelian.mono_of_kernel_ι_eq_zero f (ker.eq_zero_of_src _)
  let := isIso_of_mono_of_epi f
  exact ⟨i,j,⟨asIso f⟩⟩

include T c d in
/-- An abelian Deligne product of finite semisimple categories over an
algebraically closed field is itself semisimple. -/
theorem target_semisimple (X : E) : IsFiniteSemisimple X := by
  apply semisimple_of_split_sequences _ (LocallyFinite.finite_length (k := k) X)
  intro S hs _
  obtain ⟨i,j,⟨e⟩⟩ := T.exists_iso_simpleExterior c d S.X₃
  let := projective_simple_of_semisimple c i.rep
  let := projective_simple_of_semisimple d j.rep
  let := T.projective i.rep j.rep
  let := Projective.of_iso e (T.projective i.rep j.rep)
  let := hs.epi_g
  exact ⟨ShortComplex.Splitting.ofExactOfSection S hs.exact (Projective.factorThru (𝟙 _) S.g)
    (Projective.factorThru_comp _ _) hs.mono_f⟩

end CatLib.DeligneTensorProduct
