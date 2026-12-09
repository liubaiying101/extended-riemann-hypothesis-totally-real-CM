module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeDefs
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeConv
import Mathlib.Tactic.Lemma

/-!
# Away Hecke test functions (`awayHeckeT`, `awayHeckeS`) and convolution bridges

Proves:
- Centrality of `awayDiagS` and `AwayIntAt` preservation under `grpConv` away from `q`,
- `iso`-transport of `awayDiagT`/`awayDiagS`/`awayHeckeT`/`awayHeckeS` for `w ∉ S ∪ {v₀}`,
- `IsGrpTestFn` for `awayHeckeT` and `awayHeckeS`,
- Exact agreement of `quatConvOp`/`indefConvOp` with `quatHeckeT`/`indefQuatHeckeT` and right
  translation by `awayDiagS`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
  DoubleCoset
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

private lemma quatAdelic_ext' {D : QuatAlg F} {x y : D.QuatAdelic}
    (h : ∀ w : New.FinPlace F, D.evalAt w x = D.evalAt w y) : x = y :=
  Units.ext <| QuaternionAlgebra.ext
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).re) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imI) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imJ) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imK) (h w))

lemma awayDiagS_comm (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ : ∀ v : New.FinPlace F, D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (w : New.FinPlace F) (hw : w ≠ v₀) (x : quatAwaySubgroup D v₀) :
    awayDiagS D v₀ φ w hw * x = x * awayDiagS D v₀ φ w hw := by
  apply Subtype.ext; apply quatAdelic_ext'; intro u
  simp only [Subgroup.coe_mul, map_mul]
  by_cases hu : u = w
  · subst hu
    apply Units.map_injective (show Function.Injective (φ u).toMonoidHom from (φ u).injective)
    simp only [map_mul]
    have hs : Units.map (φ u).toMonoidHom (D.evalAt u (awayDiagS D v₀ φ u hw).1) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer u) := by
      change Units.map (φ u).toMonoidHom
        (D.evalAt u (D.singleQuatUnit u _)) = _
      rw [evalAt_singleQuatUnit_eq']
      apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]
    rw [hs]; apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, Matrix.mul_apply, mul_comm]
  · change D.evalAt u (D.singleQuatUnit w _) * D.evalAt u x.1 =
      D.evalAt u x.1 * D.evalAt u (D.singleQuatUnit w _)
    rw [evalAt_singleQuatUnit_ne'' D hu, one_mul, mul_one]

private lemma iso_map_singleQuatUnit {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀)
    {w : New.FinPlace F} (hw : w ≠ v₀) (hwS : w ∉ S) (M : GL (Fin 2) (New.LocField w)) :
    iso.toMulEquiv ⟨D_inf.singleQuatUnit w (Units.map (φ_inf w).symm.toMonoidHom M),
        evalAt_singleQuatUnit_ne'' D_inf hw.symm _⟩ =
      ⟨D_v₀.singleQuatUnit w (Units.map (φ_indef w hw).symm.toMonoidHom M),
        evalAt_singleQuatUnit_ne'' D_v₀ hw.symm _⟩ := by
  let x_inf : quatAwaySubgroup D_inf v₀ :=
    ⟨D_inf.singleQuatUnit w (Units.map (φ_inf w).symm.toMonoidHom M),
      evalAt_singleQuatUnit_ne'' D_inf hw.symm _⟩
  let x_indef : quatAwaySubgroup D_v₀ v₀ :=
    ⟨D_v₀.singleQuatUnit w (Units.map (φ_indef w hw).symm.toMonoidHom M),
      evalAt_singleQuatUnit_ne'' D_v₀ hw.symm _⟩
  apply Subtype.ext; apply quatAdelic_ext'; intro w'
  by_cases h1 : w' = v₀
  · rw [h1]; exact (iso.toMulEquiv x_inf).2.trans x_indef.2.symm
  · apply Units.map_injective
      (show Function.Injective (φ_indef w' h1).toMonoidHom from (φ_indef w' h1).injective)
    by_cases hw'S : w' ∈ S
    · rw [iso.map_evalAt_mem w' hw'S h1 x_inf]
      have hne : w' ≠ w := fun h ↦ hwS (h ▸ hw'S)
      simp [x_inf, evalAt_singleQuatUnit_ne'' D_inf hne, evalAt_singleQuatUnit_ne'' D_v₀ hne]
    · rw [iso.map_evalAt_notMem w' h1 hw'S x_inf]
      by_cases hww' : w' = w
      · subst hww'
        apply Units.ext; simp [x_inf, evalAt_singleQuatUnit_eq']
      · simp [x_inf, evalAt_singleQuatUnit_ne'' D_inf hww', evalAt_singleQuatUnit_ne'' D_v₀ hww']

lemma iso_map_awayDiagT {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀)
    {w : New.FinPlace F} (hw : w ≠ v₀) (hwS : w ∉ S) :
    iso.toMulEquiv (awayDiagT D_inf v₀ φ_inf w hw) = awayDiagTAt D_v₀ v₀ w hw (φ_indef w hw) :=
  iso_map_singleQuatUnit iso hw hwS _

lemma iso_map_awayDiagS {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀)
    {w : New.FinPlace F} (hw : w ≠ v₀) (hwS : w ∉ S) :
    iso.toMulEquiv (awayDiagS D_inf v₀ φ_inf w hw) = awayDiagSAt D_v₀ v₀ w hw (φ_indef w hw) :=
  iso_map_singleQuatUnit iso hw hwS _

lemma K_away_inf_indefLevel {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀) (𝒪₀ : D_v₀.QuatOrder) (m : ℕ) :
    K_away_inf D_v₀ v₀ (indefLevelSubgroup iso 𝒪₀ m) = indefAwaySubgroup iso := by
  ext x; constructor
  · rintro ⟨hx, _⟩; change (quatProductEquiv D_v₀ v₀ x.1).1 ∈ indefAwaySubgroup iso at hx
    simpa [quatProductEquiv, show D_v₀.evalAt v₀ x.1 = 1 from x.2] using hx
  · intro hx
    refine ⟨?_, ?_⟩
    · change (quatProductEquiv D_v₀ v₀ x.1).1 ∈ indefAwaySubgroup iso
      simpa [quatProductEquiv, show D_v₀.evalAt v₀ x.1 = 1 from x.2] using hx
    · change D_v₀.evalAt v₀ x.1 ∈ divCongruence D_v₀ 𝒪₀ v₀ m
      rw [x.2]; exact (divCongruence D_v₀ 𝒪₀ v₀ m).one_mem

lemma iso_awayHeckeT_eq {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀) (𝒪₀ : D_v₀.QuatOrder) (m : ℕ)
    {w : New.FinPlace F} (hw : w ≠ v₀) (hwS : w ∉ S) (y : quatAwaySubgroup D_v₀ v₀) :
    awayHeckeT D_inf v₀ φ_inf K₀ w hw (iso.toMulEquiv.symm y) =
      awayHeckeTAt D_v₀ v₀ (indefLevelSubgroup iso 𝒪₀ m) w hw (φ_indef w hw) y := by
  dsimp only [awayHeckeT, awayHeckeTAt]
  rw [K_away_inf_indefLevel iso 𝒪₀ m]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨k₁, hk₁, k₂, hk₂, h⟩
    refine ⟨iso.toMulEquiv k₁, ⟨k₁, hk₁, rfl⟩, iso.toMulEquiv k₂, ⟨k₂, hk₂, rfl⟩, ?_⟩
    have hdiag : awayDiagTAt D_v₀ v₀ w hw (φ_indef w hw) =
        iso.toMulEquiv (awayDiagTAt D_inf v₀ w hw (φ_inf w)) := (iso_map_awayDiagT iso hw hwS).symm
    rw [hdiag, ← map_mul, ← map_mul, ← h, iso.toMulEquiv.apply_symm_apply]
  · rintro ⟨k₁', ⟨k₁, hk₁, rfl⟩, k₂', ⟨k₂, hk₂, rfl⟩, h⟩
    refine ⟨k₁, hk₁, k₂, hk₂, iso.toMulEquiv.injective ?_⟩
    have hdiag : iso.toMulEquiv (awayDiagTAt D_inf v₀ w hw (φ_inf w)) =
        awayDiagTAt D_v₀ v₀ w hw (φ_indef w hw) := iso_map_awayDiagT iso hw hwS
    rw [iso.toMulEquiv.apply_symm_apply, map_mul, map_mul, hdiag]
    exact h

lemma iso_awayHeckeS_eq {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀) (𝒪₀ : D_v₀.QuatOrder) (m : ℕ)
    {w : New.FinPlace F} (hw : w ≠ v₀) (hwS : w ∉ S) (y : quatAwaySubgroup D_v₀ v₀) :
    awayHeckeS D_inf v₀ φ_inf K₀ w hw (iso.toMulEquiv.symm y) =
      awayHeckeSAt D_v₀ v₀ (indefLevelSubgroup iso 𝒪₀ m) w hw (φ_indef w hw) y := by
  dsimp only [awayHeckeS, awayHeckeSAt]
  rw [K_away_inf_indefLevel iso 𝒪₀ m]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · intro h
    refine ⟨_, h, ?_⟩
    have hdiag : iso.toMulEquiv (awayDiagSAt D_inf v₀ w hw (φ_inf w)) =
        awayDiagSAt D_v₀ v₀ w hw (φ_indef w hw) := iso_map_awayDiagS iso hw hwS
    change iso.toMulEquiv ((awayDiagSAt D_inf v₀ w hw (φ_inf w))⁻¹ * iso.toMulEquiv.symm y) = _
    rw [map_mul, map_inv, hdiag, iso.toMulEquiv.apply_symm_apply]
  · rintro ⟨u, hu, hu_eq⟩
    have hdiag : iso.toMulEquiv (awayDiagSAt D_inf v₀ w hw (φ_inf w)) =
        awayDiagSAt D_v₀ v₀ w hw (φ_indef w hw) := iso_map_awayDiagS iso hw hwS
    have hu' : iso.toMulEquiv ((awayDiagSAt D_inf v₀ w hw (φ_inf w))⁻¹ * iso.toMulEquiv.symm y) =
        iso.toMulEquiv u := by
      rw [map_mul, map_inv, hdiag, iso.toMulEquiv.apply_symm_apply]
      exact hu_eq.symm
    exact iso.toMulEquiv.injective hu' ▸ hu

lemma defTestFn_awayHeckeT_eq_doubleCoset (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (m : ℕ) (K' K₀ : Subgroup D_inf.QuatAdelic) (hK₀_le : K₀ ≤ K')
    (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (w : New.FinPlace F) (hw : w ≠ v₀) (g : D_inf.QuatAdelic) :
    defTestFn D_inf v₀ (φ_inf v₀) (awayHeckeT D_inf v₀ φ_inf K₀ w hw)
        (grpInd (New.localCongruence (Fin 2) v₀ m)) g =
      if g ∈ doubleCoset (awayDiagT D_inf v₀ φ_inf w hw).1 (K₀ : Set _) K₀ then 1 else 0 := by
  let g₀ := (awayDiagT D_inf v₀ φ_inf w hw).1
  have hK₀ (u : D_inf.QuatAdelic) : u ∈ K₀ ↔
      (quatProductEquiv D_inf v₀ u).1 ∈ K_away_inf D_inf v₀ K₀ ∧
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m :=
    mem_K₀_iff_product D_inf v₀ (φ_inf v₀) m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀ u
  have hg₀_prod : (quatProductEquiv D_inf v₀ g₀).1 = awayDiagT D_inf v₀ φ_inf w hw ∧
      D_inf.evalAt v₀ g₀ = 1 :=
    ⟨Subtype.ext (by
        change g₀ * (D_inf.singleQuatUnit v₀ (D_inf.evalAt v₀ g₀))⁻¹ = g₀
        rw [(awayDiagT D_inf v₀ φ_inf w hw).2, map_one, inv_one, mul_one]),
      (awayDiagT D_inf v₀ φ_inf w hw).2⟩
  dsimp only [defTestFn, grpProdFn, awayHeckeT, awayHeckeTAt, awayDiagT, grpInd]
  dsimp only [g₀, awayDiagT] at hK₀ hg₀_prod ⊢
  by_cases hg : g ∈ doubleCoset (awayDiagTAt D_inf v₀ w hw (φ_inf w)).1 (K₀ : Set _) K₀
  · obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hg
    have hk₁p := (hK₀ k₁).mp hk₁; have hk₂p := (hK₀ k₂).mp hk₂
    have h1 : (quatProductEquiv D_inf v₀ (k₁ * (awayDiagTAt D_inf v₀ w hw (φ_inf w)).1 * k₂)).1 =
        (quatProductEquiv D_inf v₀ k₁).1 * awayDiagTAt D_inf v₀ w hw (φ_inf w) *
          (quatProductEquiv D_inf v₀ k₂).1 := by
      rw [map_mul, map_mul, Prod.fst_mul, Prod.fst_mul, hg₀_prod.1]
    have h2 : Units.map (φ_inf v₀).toMonoidHom
          (D_inf.evalAt v₀ (k₁ * (awayDiagTAt D_inf v₀ w hw (φ_inf w)).1 * k₂)) ∈
        New.localCongruence (Fin 2) v₀ m := by
      simp only [map_mul, hg₀_prod.2, mul_one]
      exact (New.localCongruence (Fin 2) v₀ m).mul_mem hk₁p.2 hk₂p.2
    have h1' : ∃ k₁' ∈ K_away_inf D_inf v₀ K₀, ∃ k₂' ∈ K_away_inf D_inf v₀ K₀,
        (quatProductEquiv D_inf v₀ (k₁ * (awayDiagTAt D_inf v₀ w hw (φ_inf w)).1 * k₂)).1 =
          k₁' * awayDiagTAt D_inf v₀ w hw (φ_inf w) * k₂' := ⟨_, hk₁p.1, _, hk₂p.1, h1⟩
    rw [show (if ∃ k₁' ∈ K_away_inf D_inf v₀ K₀, ∃ k₂' ∈ K_away_inf D_inf v₀ K₀,
        (quatProductEquiv D_inf v₀ (k₁ * (awayDiagTAt D_inf v₀ w hw (φ_inf w)).1 * k₂)).1 =
          k₁' * awayDiagTAt D_inf v₀ w hw (φ_inf w) * k₂' then (1 : ℂ) else 0) = 1 from by
        simp only [h1', ↓reduceIte],
      show (if Units.map (φ_inf v₀).toMonoidHom
          (D_inf.evalAt v₀ (k₁ * (awayDiagTAt D_inf v₀ w hw (φ_inf w)).1 * k₂)) ∈
        New.localCongruence (Fin 2) v₀ m then (1 : ℂ) else 0) = 1 from by
        simp only [h2, ↓reduceIte], mul_one]
    simp only [hg, ↓reduceIte]
  · simp only [hg, ↓reduceIte]
    by_cases h1 : ∃ k₁ ∈ K_away_inf D_inf v₀ K₀, ∃ k₂ ∈ K_away_inf D_inf v₀ K₀,
        (quatProductEquiv D_inf v₀ g).1 = k₁ * awayDiagTAt D_inf v₀ w hw (φ_inf w) * k₂
    · have h2 : Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ g) ∉
          New.localCongruence (Fin 2) v₀ m := by
        intro hv₀; apply hg
        obtain ⟨k₁, hk₁, k₂, hk₂, h_eq⟩ := h1
        have hk₁v : D_inf.evalAt v₀ k₁.1 = 1 := k₁.2
        have hk₂v : D_inf.evalAt v₀ k₂.1 = 1 := k₂.2
        let u₂ : D_inf.QuatAdelic := k₂.1 * D_inf.singleQuatUnit v₀ (D_inf.evalAt v₀ g)
        have hu₂ : u₂ ∈ K₀ := (hK₀ u₂).mpr ⟨by
            have hp : (quatProductEquiv D_inf v₀ u₂).1 = k₂ := Subtype.ext <| by
              change u₂ * (D_inf.singleQuatUnit v₀ (D_inf.evalAt v₀ u₂))⁻¹ = k₂.1
              rw [show D_inf.evalAt v₀ u₂ = D_inf.evalAt v₀ g by
                simp [u₂, map_mul, hk₂v, evalAt_singleQuatUnit_eq']]
              dsimp only [u₂]; group
            exact hp ▸ hk₂,
          by simpa [u₂, map_mul, hk₂v, evalAt_singleQuatUnit_eq'] using hv₀⟩
        refine mem_doubleCoset.mpr ⟨k₁.1, hk₁, u₂, hu₂, ?_⟩
        apply quatAdelic_ext'; intro q
        by_cases hqv : q = v₀
        · rw [hqv]
          simp only [map_mul, u₂, hk₁v, hk₂v, evalAt_singleQuatUnit_eq', one_mul]
          rw [hg₀_prod.2, one_mul]
        · have h_q := congrArg (fun x : quatAwaySubgroup D_inf v₀ ↦ D_inf.evalAt q x.1) h_eq
          have hgq : D_inf.evalAt q (quatProductEquiv D_inf v₀ g).1.1 = D_inf.evalAt q g := by
            have hinv := congrArg (D_inf.evalAt q) ((quatProductEquiv D_inf v₀).left_inv g).symm
            change D_inf.evalAt q g = D_inf.evalAt q ((quatProductEquiv D_inf v₀ g).1.1 *
              D_inf.singleQuatUnit v₀ (D_inf.evalAt v₀ g)) at hinv
            rw [map_mul, evalAt_singleQuatUnit_ne'' D_inf hqv, mul_one] at hinv
            exact hinv.symm
          simpa [u₂, map_mul, evalAt_singleQuatUnit_ne'' D_inf hqv] using hgq.symm.trans h_q
      simp only [h1, ↓reduceIte, h2, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

lemma isGrpTestFn_awayHeckeT (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (m : ℕ) (K' K₀ : Subgroup D_inf.QuatAdelic)
    (hK₀_open : IsOpen (K₀ : Set D_inf.QuatAdelic)) (hK₀_cpt : IsCompact (K₀ : Set D_inf.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (w : New.FinPlace F) (hw : w ≠ v₀) :
    IsGrpTestFn (K_away_inf D_inf v₀ K₀) (awayHeckeT D_inf v₀ φ_inf K₀ w hw) := by
  let g₀ := (awayDiagT D_inf v₀ φ_inf w hw).1
  have hdef : defTestFn D_inf v₀ (φ_inf v₀) (awayHeckeT D_inf v₀ φ_inf K₀ w hw)
      (grpInd (New.localCongruence (Fin 2) v₀ m)) =
      fun g ↦ if g ∈ doubleCoset g₀ (K₀ : Set _) K₀ then 1 else 0 :=
    funext (defTestFn_awayHeckeT_eq_doubleCoset D_inf v₀ φ_inf m K' K₀ hK₀_le hK'_away hK₀_char
      hmax_v₀ w hw)
  have _ := finite_decompQuotient_quat hK₀_open hK₀_cpt g₀
  have hmem_iff (x : D_inf.QuatAdelic) :
      x ∈ doubleCoset g₀ (K₀ : Set _) K₀ ↔ ∃ k₁ ∈ K₀, ∃ k₂ ∈ K₀, x = k₁ * g₀ * k₂ :=
    mem_doubleCoset
  have hquat : IsQuatTestFn D_inf K₀ (defTestFn D_inf v₀ (φ_inf v₀)
      (awayHeckeT D_inf v₀ φ_inf K₀ w hw) (grpInd (New.localCongruence (Fin 2) v₀ m))) := by
    rw [hdef]
    refine ⟨fun u hu g ↦ if_congr ((hmem_iff (u * g)).trans <|
        ⟨fun ⟨k₁, hk₁, k₂, hk₂, h⟩ ↦ (hmem_iff g).mpr ⟨u⁻¹ * k₁, K₀.mul_mem (K₀.inv_mem hu) hk₁, k₂, hk₂,
            by simp only [mul_assoc, ← h]; group⟩,
          fun hg ↦ let ⟨k₁, hk₁, k₂, hk₂, h⟩ := (hmem_iff g).mp hg
            ⟨u * k₁, K₀.mul_mem hu hk₁, k₂, hk₂, by simp only [mul_assoc, h]⟩⟩) rfl rfl,
      fun u hu g ↦ if_congr ((hmem_iff (g * u)).trans <|
        ⟨fun ⟨k₁, hk₁, k₂, hk₂, h⟩ ↦ (hmem_iff g).mpr ⟨k₁, hk₁, k₂ * u⁻¹, K₀.mul_mem hk₂ (K₀.inv_mem hu),
            by rw [← mul_assoc, ← h]; group⟩,
         fun hg ↦ let ⟨k₁, hk₁, k₂, hk₂, h⟩ := (hmem_iff g).mp hg
            ⟨k₁, hk₁, k₂ * u, K₀.mul_mem hk₂ hu, by simp only [← mul_assoc, h]⟩⟩) rfl rfl, ?_⟩
    refine (Set.finite_range (fun q : DecompQuotient K₀ K₀ g₀ ↦
        QuotientGroup.mk (s := K₀) ((q.out : D_inf.QuatAdelic) * g₀))).subset fun q hq ↦ ?_
    have hmem : q.out ∈ doubleCoset g₀ (K₀ : Set _) K₀ :=
      by_contra fun hn ↦ hq (by simp [hn])
    obtain ⟨k₁, hk₁, k₂, hk₂, h⟩ := (hmem_iff q.out).mp hmem
    let wq : DecompQuotient K₀ K₀ g₀ := QuotientGroup.mk ⟨k₁, hk₁⟩
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct g₀ • K₀).subgroupOf K₀) ⟨k₁, hk₁⟩
    refine ⟨wq, ?_⟩
    rw [← QuotientGroup.out_eq' q]
    refine QuotientGroup.eq.mpr ?_
    have h_eq : (wq.out : D_inf.QuatAdelic) = k₁ * (n : D_inf.QuatAdelic) := by
      simpa [wq, Subgroup.coe_mul] using congrArg Subtype.val hn
    have hq_mem : ((wq.out : D_inf.QuatAdelic) * g₀)⁻¹ * q.out =
        (g₀⁻¹ * ((n⁻¹ : K₀) : D_inf.QuatAdelic) * g₀) * k₂ := by
      rw [h, h_eq]; change _ = (g₀⁻¹ * (n : D_inf.QuatAdelic)⁻¹ * g₀) * k₂; group
    rw [hq_mem]
    exact K₀.mul_mem (conj_mem_of_stabilizer g₀ n⁻¹) hk₂
  have hne₁ : ∃ x, awayHeckeT D_inf v₀ φ_inf K₀ w hw x ≠ 0 :=
    ⟨awayDiagT D_inf v₀ φ_inf w hw, by
      change (if ∃ k₁ ∈ K_away_inf D_inf v₀ K₀, ∃ k₂ ∈ K_away_inf D_inf v₀ K₀,
        awayDiagT D_inf v₀ φ_inf w hw = k₁ * awayDiagT D_inf v₀ φ_inf w hw * k₂ then (1 : ℂ) else 0) ≠ 0
      simp only [show ∃ k₁ ∈ K_away_inf D_inf v₀ K₀, ∃ k₂ ∈ K_away_inf D_inf v₀ K₀,
        awayDiagT D_inf v₀ φ_inf w hw = k₁ * awayDiagT D_inf v₀ φ_inf w hw * k₂ from
        ⟨1, (K_away_inf D_inf v₀ K₀).one_mem, 1, (K_away_inf D_inf v₀ K₀).one_mem, by simp⟩, ↓reduceIte]
      exact one_ne_zero⟩
  have hne₂ : ∃ x, grpInd (New.localCongruence (Fin 2) v₀ m) x ≠ 0 :=
    ⟨1, by simp [grpInd, (New.localCongruence (Fin 2) v₀ m).one_mem]⟩
  exact ((isGrpTestFn_defTestFn_iff D_inf v₀ (φ_inf v₀) m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀
    hne₁ hne₂).mp hquat).1

lemma isGrpTestFn_awayHeckeS (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ : ∀ w : New.FinPlace F, D.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (K₀ : Subgroup D.QuatAdelic) (w : New.FinPlace F) (hw : w ≠ v₀) :
    IsGrpTestFn (K_away_inf D v₀ K₀) (awayHeckeS D v₀ φ K₀ w hw) := by
  let s := awayDiagS D v₀ φ w hw
  have hs_comm : ∀ x, s⁻¹ * x = x * s⁻¹ := fun x ↦ by
    have := awayDiagS_comm D v₀ φ w hw x
    calc s⁻¹ * x = s⁻¹ * (x * s) * s⁻¹ := by group
      _ = s⁻¹ * (s * x) * s⁻¹ := by rw [this]
      _ = x * s⁻¹ := by group
  refine ⟨fun u hu g ↦ ?_, fun u hu g ↦ ?_, (Set.finite_singleton (QuotientGroup.mk s)).subset fun q hq ↦ ?_⟩
  · change (if s⁻¹ * (u * g) ∈ K_away_inf D v₀ K₀ then (1 : ℂ) else 0) =
      if s⁻¹ * g ∈ K_away_inf D v₀ K₀ then 1 else 0
    rw [show s⁻¹ * (u * g) = u * (s⁻¹ * g) by rw [← mul_assoc, hs_comm u, mul_assoc],
      (K_away_inf D v₀ K₀).mul_mem_cancel_left hu]
  · change (if s⁻¹ * (g * u) ∈ K_away_inf D v₀ K₀ then (1 : ℂ) else 0) =
      if s⁻¹ * g ∈ K_away_inf D v₀ K₀ then 1 else 0
    rw [← mul_assoc, (K_away_inf D v₀ K₀).mul_mem_cancel_right hu]
  · have hmem : s⁻¹ * q.out ∈ K_away_inf D v₀ K₀ := by
      by_contra hn; apply hq; change (if s⁻¹ * q.out ∈ K_away_inf D v₀ K₀ then (1 : ℂ) else 0) = 0
      simp [hn]
    exact (QuotientGroup.out_eq' q).symm.trans (QuotientGroup.eq.mpr hmem).symm

end Lib.HilbertGalois.SJL
