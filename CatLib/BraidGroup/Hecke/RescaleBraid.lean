/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:30:15 +08:00
-/
module

public import CatLib.BraidGroup.Hecke.Representation
public import CatLib.BraidGroup.Hecke.Rescale
public import CatLib.CategoryTheory.Monoidal.Braid.Permutation

/-! # Writhe under a change of Hecke normalization -/

@[expose] public section
namespace CatLib.HeckeAlgebra
open ArtinBraid

/-- Rescaling every generator by a unit rescales the image of a braid by
that unit raised to the signed exponent sum. -/
theorem rescale_braid {k : Type*} [CommRing k] {a b a' b' : k} [Invertible b] [Invertible b']
    (s : kˣ) (ha : a' = (s:k) * a) (hb : b' = (s:k) * s * b)
    {n : ℕ} (g : GroupOn n) :
    rescale s ha hb (braid a' b' n g) =
      ((s ^ (writhe n g).toAdd : kˣ) : k) • braid a b n g := by
  let F := (rescale s ha hb).toMonoidHom.comp (braid a' b' n)
  let G : GroupOn n →* HeckeAlgebra k a b n :=
    { toFun x := ((s ^ (writhe n x).toAdd : kˣ) : k) • braid a b n x
      map_one' := by simp
      map_mul' x y := by
        rw [map_mul (writhe n), map_mul (braid a b n), toAdd_mul, zpow_add, Units.val_mul, smul_mul_assoc,
          mul_smul_comm, smul_smul] }
  have e : F.toHomUnits = G.toHomUnits := by
    apply GroupOn.hom_ext
    intro i
    apply Units.ext
    change rescale s ha hb (braid a' b' n (generator n i)) =
      ((s ^ (writhe n (generator n i)).toAdd : kˣ) : k) • braid a b n (generator n i)
    rw [braid_generator, braid_generator, writhe_generator, rescale_T]
    simp
  exact congrArg Units.val (DFunLike.congr_fun e g)

end CatLib.HeckeAlgebra
