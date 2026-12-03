import OMAStatements.S_mo_506633

-- Credit: @bing2572770813-cell

open CategoryTheory ModuleCat Matrix Module
open OMA.S_mo_506633

namespace OMA.S_mo_506633

private theorem cover_cyclic {A : Type} [Ring A] {P S : ModuleCat A}
    [Simple S] (π : P ⟶ S) (hπ : IsEssentialEpi π) :
    ∃ x : P, Function.Surjective (LinearMap.toSpanSingleton A P x) := by
  have := hπ.1
  have hne : π ≠ 0 := fun h => id_nonzero S <|
    (cancel_epi π).mp (by rw [h]; simp)
  obtain ⟨x, hx⟩ : ∃ x : P, π x ≠ 0 := by
    by_contra! h
    apply hne
    ext x
    exact h x
  let f : ModuleCat.of A A ⟶ P := ModuleCat.ofHom (LinearMap.toSpanSingleton A P x)
  have hcomp : f ≫ π ≠ 0 := by
    intro he
    apply hx
    have hh := congrArg (fun g : ModuleCat.of A A ⟶ S => g 1) he
    simpa [f] using hh
  exact ⟨x, (ModuleCat.epi_iff_surjective f).mp (hπ.2 f (epi_of_nonzero_to_simple hcomp))⟩

private theorem cover_hom_zero {A : Type} [Ring A] {P S T : ModuleCat A}
    [Simple S] [Simple T] (π : P ⟶ S) (hπ : IsEssentialEpi π)
    (hne : IsEmpty (S ≅ T)) (f : P ⟶ T) : f = 0 := by
  by_contra hf
  have : Epi f := epi_of_nonzero_to_simple hf
  have : Epi π := hπ.1
  let ι : ModuleCat.of A (LinearMap.ker f.hom) ⟶ P := ModuleCat.ofHom f.hom.ker.subtype
  have hzero : ι ≫ π = 0 := by
    by_contra h
    have hsur := (ModuleCat.epi_iff_surjective ι).mp (hπ.2 ι (epi_of_nonzero_to_simple h))
    apply hf
    ext x
    obtain ⟨z, hz⟩ := hsur x
    change z.val = x at hz
    rw [← hz]
    exact z.property
  have hker : f.hom.ker ≤ π.hom.ker := by
    intro x hx
    exact congrArg (fun g : ModuleCat.of A f.hom.ker ⟶ S => g ⟨x,hx⟩) hzero
  let e := f.hom.quotKerEquivOfSurjective ((ModuleCat.epi_iff_surjective f).mp inferInstance)
  let g : T ⟶ S := ModuleCat.ofHom ((f.hom.ker.liftQ π.hom hker).comp e.symm.toLinearMap)
  have he : f ≫ g = π := by
    ext x
    change f.hom.ker.liftQ π.hom hker (e.symm (f.hom x)) = π.hom x
    have hex : e (f.hom.ker.mkQ x) = f.hom x := rfl
    rw [← hex, e.symm_apply_apply]
    rfl
  have hg : g ≠ 0 := by
    intro hg
    have hπ0 : π = 0 := by simpa [hg] using he.symm
    exact id_nonzero S ((cancel_epi π).mp (by rw [hπ0]; simp))
  have := isIso_of_hom_simple hg
  exact hne.false (asIso g).symm

end OMA.S_mo_506633

theorem OMA.solution : type_of% @OMA.S_mo_506633.main := by
  intro K A _ _ _ _ _ _ ι _ _ S P π hS hpair _ hcov
  let (i : ι) : Simple (S i) := hS i
  have hdiag (i : ι) : 0 < (Module.finrank K (P i ⟶ S i) : ℝ) := by
    obtain ⟨x, hx⟩ := cover_cyclic (π i) (hcov i).2
    let f := LinearMap.toSpanSingleton A (P i) x
    have : Module.Finite K (P i) := Module.Finite.of_surjective (f.restrictScalars K) hx
    have : Epi (π i) := (hcov i).2.1
    have : Module.Finite K (S i) := Module.Finite.of_surjective ((π i).hom.restrictScalars K)
      ((ModuleCat.epi_iff_surjective (π i)).mp inferInstance)
    let L : (P i ⟶ S i) →ₗ[K] (P i →ₗ[K] S i) :=
      { toFun := fun g => g.hom.restrictScalars K
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have : Module.Finite K (P i ⟶ S i) :=
      FiniteDimensional.of_injective L (fun _ _ he =>
        ModuleCat.hom_injective (LinearMap.restrictScalars_injective K he))
    have hn : π i ≠ 0 := fun he => id_nonzero (S i) <|
      (cancel_epi (π i)).mp (by rw [he]; simp)
    have := nontrivial_of_ne (π i) 0 hn
    exact_mod_cast (Module.finrank_pos (R := K) (M := P i ⟶ S i))
  have he : cartanMatrix (K := K) S P =
      Matrix.diagonal (fun i => (Module.finrank K (P i ⟶ S i) : ℝ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [cartanMatrix]
    · let : Subsingleton (P i ⟶ S j) := ⟨fun f g =>
        (cover_hom_zero (π i) (hcov i).2 (hpair h) f).trans
          (cover_hom_zero (π i) (hcov i).2 (hpair h) g).symm⟩
      simp [cartanMatrix, Matrix.diagonal, h, Module.finrank_zero_of_subsingleton]
  rw [he, Matrix.posDef_diagonal_iff]
  exact hdiag
