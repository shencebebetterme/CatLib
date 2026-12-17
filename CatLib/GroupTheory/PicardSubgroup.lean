/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:50:34 +08:00
-/
module

public import CatLib.GroupTheory.PicardAction
public import CatLib.GroupTheory.CharacterCount

/-! # Induction and the kernel of the pointed Picard boundary -/

@[expose] public section
noncomputable section
namespace CatLib.PointedPicard
open AbelianThreeCocycle
open scoped Classical
variable {G k : Type*} [CommGroup G] [Field k] (q : quadraticForms G kˣ) (B : Subgroup G)

def subform : quadraticForms B kˣ :=
  ⟨fun x => q.val x, fun x => q.property.1 x,fun x y z => q.property.2 x y z⟩

variable [Finite G] [IsAlgClosed k] [CharZero k]

local instance finiteCharacters : Finite (G →* kˣ) :=
  Finite.of_equiv G (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G k).some.symm.toEquiv

def induceShift (g : fixed (subform q B)) : (G →* kˣ) →* G :=
  B.subtype.comp ((shift g).comp (MonoidHom.domRestrictHom B kˣ))

omit [Finite G] [IsAlgClosed k] [CharZero k] in
theorem induce_admissible (g : fixed (subform q B)) : Admissible q (induceShift q B g) :=
  fun χ => admissible g (χ.domRestrict B)

theorem induce_mul (g h : fixed (subform q B)) :
    (induce_admissible q B (g*h)).element =
      (induce_admissible q B g).element * (induce_admissible q B h).element := by
  apply shift_injective
  apply MonoidHom.ext
  intro χ
  rw [shift_mul,shift_element,shift_element,shift_element]
  exact congrArg Subtype.val (shift_mul g h (χ.domRestrict B))

/-- Extend a shift by restricting the input character and including the output degree. -/
def induce : fixed (subform q B) →* fixed q :=
  MonoidHom.mk' (fun g => (induce_admissible q B g).element) (induce_mul q B)

theorem shift_induce (g : fixed (subform q B)) (χ : G →* kˣ) :
    shift (induce q B g) χ = (shift g (χ.domRestrict B)).val :=
  DFunLike.congr_fun (shift_element (induce_admissible q B g)) χ

theorem induce_injective : Function.Injective (induce q B) := by
  intro g h e
  apply shift_injective
  apply MonoidHom.ext
  intro ψ
  obtain ⟨χ,rfl⟩ := MonoidHom.domRestrict_surjective k B ψ
  apply Subtype.ext
  exact (shift_induce q B g χ).symm.trans ((congrArg (fun t => shift t χ) e).trans
    (shift_induce q B h χ))

variable {q B}

theorem shift_vanish (g : fixed q) (s : (shift g).range ≤ B)
    (χ : G →* kˣ) (t : χ.domRestrict B = 1) : shift g χ = 1 := by
  apply (CommGroup.forall_apply_eq_apply_iff G (M := k)).mp
  intro ψ
  obtain ⟨φ,rfl⟩ := (admissible g).bijective.2 ψ
  have h := (admissible g).polarize χ φ
  rw [show χ (shift g φ) = 1 from DFunLike.congr_fun t ⟨_,s ⟨φ,rfl⟩⟩,one_mul,symm] at h
  change φ (shift g χ) / bilinear q (shift g φ) (shift g χ) = _
  rw [h,div_self',map_one]

theorem mem_induce_iff (g : fixed q) : g ∈ (induce q B).range ↔ (shift g).range ≤ B := by
  constructor
  · rintro ⟨h,rfl⟩ x ⟨χ,rfl⟩
    rw [shift_induce]
    exact Subtype.property _
  · intro s
    let F := MonoidHom.domRestrictHom B kˣ
    let f := (shift g).codRestrict B (fun χ => s ⟨χ,rfl⟩)
    have le : F.ker ≤ f.ker := fun χ t => Subtype.ext (shift_vanish g s χ t)
    obtain ⟨r,hr⟩ := (MonoidHom.domRestrict_surjective k B).hasRightInverse
    let d := F.liftOfRightInverse r hr ⟨f,le⟩
    have e (χ : G →* kˣ) : d (F χ) = f χ := F.liftOfRightInverse_comp_apply r hr ⟨f,le⟩ χ
    have h : Admissible (subform q B) d := by
      intro ψ
      obtain ⟨χ,rfl⟩ := hr.surjective ψ
      rw [e]
      exact admissible g χ
    refine ⟨h.element,shift_injective (MonoidHom.ext fun χ => ?_)⟩
    rw [shift_induce,shift_element]
    exact congrArg Subtype.val (e χ)

/-- Proposition 5.17. -/
theorem radical_range (q : quadraticForms G kˣ) :
    (induce q (bilinear q).ker).range = (boundary q).ker := by
  ext g
  rw [mem_induce_iff]
  constructor
  · intro s
    apply (ker_iff g).mpr
    intro x
    apply shift_vanish g s
    exact MonoidHom.ext fun y => (symm q x y).trans (DFunLike.congr_fun
      (MonoidHom.mem_ker.mp y.property) x)
  · rintro h _ ⟨χ,rfl⟩
    exact shift_radical g h χ

def radicalEquiv (q : quadraticForms G kˣ) :
    fixed (subform q (bilinear q).ker) ≃* (boundary q).ker :=
  (MonoidHom.ofInjective (induce_injective q (bilinear q).ker)).trans
    (MulEquiv.subgroupCongr (radical_range q))

end CatLib.PointedPicard
