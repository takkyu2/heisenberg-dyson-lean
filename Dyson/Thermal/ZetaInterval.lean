module
public import Dyson.Thermal.ZetaSteps

/-! Witnesses aⱼ = isqrt(10^52 // j^5) for j from 1 to 35.
Both inequalities are checked by the kernel at every step. -/

@[expose] public section
noncomputable section
open Finset Real
namespace Dyson.Thermal

theorem total_1 : Encloses 1 100000000000000000000000000 :=
  enclose_step 100000000000000000000000000 empty_sum (by decide +kernel)

theorem total_2 : Encloses 2 117677669529663688110021109 :=
  enclose_step 17677669529663688110021109 total_1 (by decide +kernel)

theorem total_3 : Encloses 3 124092672520659529937900539 :=
  enclose_step 6415002990995841827879430 total_2 (by decide +kernel)

theorem total_4 : Encloses 4 127217672520659529937900539 :=
  enclose_step 3125000000000000000000000 total_3 (by decide +kernel)

theorem total_5 : Encloses 5 129006526902659361695027877 :=
  enclose_step 1788854381999831757127338 total_4 (by decide +kernel)

theorem total_6 : Encloses 6 130140549931725647851600693 :=
  enclose_step 1134023029066286156572816 total_5 (by decide +kernel)

theorem total_7 : Encloses 7 130911905999091417703058890 :=
  enclose_step 771356067365769851458197 total_6 (by decide +kernel)

theorem total_8 : Encloses 8 131464333171893407956497049 :=
  enclose_step 552427172801990253438159 total_7 (by decide +kernel)

theorem total_9 : Encloses 9 131875855805638263923575238 :=
  enclose_step 411522633744855967078189 total_8 (by decide +kernel)

theorem total_10 : Encloses 10 132192083571655101856775127 :=
  enclose_step 316227766016837933199889 total_9 (by decide +kernel)

theorem total_11 : Encloses 11 132441266501058212288714641 :=
  enclose_step 249182929403110431939514 total_10 (by decide +kernel)

theorem total_12 : Encloses 12 132641735344526832345835873 :=
  enclose_step 200468843468620057121232 total_11 (by decide +kernel)

theorem total_13 : Encloses 13 132805847828617136819805796 :=
  enclose_step 164112484090304473969923 total_12 (by decide +kernel)

theorem total_14 : Encloses 14 132942205605103067628318323 :=
  enclose_step 136357776485930808512527 total_13 (by decide +kernel)

theorem total_15 : Encloses 15 133056960667212917017508819 :=
  enclose_step 114755062109849389190496 total_14 (by decide +kernel)

theorem total_16 : Encloses 16 133154616917212917017508819 :=
  enclose_step 97656250000000000000000 total_15 (by decide +kernel)

theorem total_17 : Encloses 17 133238539278817184482394253 :=
  enclose_step 83922361604267464885434 total_16 (by decide +kernel)

theorem total_18 : Encloses 18 133311286890050368384081582 :=
  enclose_step 72747611233183901687329 total_17 (by decide +kernel)

theorem total_19 : Encloses 19 133374836954834457515911833 :=
  enclose_step 63550064784089131830251 total_18 (by decide +kernel)

theorem total_20 : Encloses 20 133430738654271952258322062 :=
  enclose_step 55901699437494742410229 total_19 (by decide +kernel)

theorem total_21 : Encloses 21 133480221169064694294890338 :=
  enclose_step 49482514792742036568276 total_20 (by decide +kernel)

theorem total_22 : Encloses 22 133524270903848911326770180 :=
  enclose_step 44049734784217031879842 total_21 (by decide +kernel)

theorem total_23 : Encloses 23 133563687617281250601378525 :=
  enclose_step 39416713432339274608345 total_22 (by decide +kernel)

theorem total_24 : Encloses 24 133599125836939572043771425 :=
  enclose_step 35438219658321442392900 total_23 (by decide +kernel)

theorem total_25 : Encloses 25 133631125836939572043771425 :=
  enclose_step 32000000000000000000000 total_24 (by decide +kernel)

theorem total_26 : Encloses 26 133660137099533977965653697 :=
  enclose_step 29011262594405921882272 total_25 (by decide +kernel)

theorem total_27 : Encloses 27 133686536288797335339430978 :=
  enclose_step 26399189263357373777281 total_26 (by decide +kernel)

theorem total_28 : Encloses 28 133710641165902515647289046 :=
  enclose_step 24104877105180307858068 total_27 (by decide +kernel)

theorem total_29 : Encloses 29 133732721467707159150635844 :=
  enclose_step 22080301804643503346798 total_28 (by decide +kernel)

theorem total_30 : Encloses 30 133753007488355498636319435 :=
  enclose_step 20286020648339485683591 total_29 (by decide +kernel)

theorem total_31 : Encloses 31 133771696905840074588526878 :=
  enclose_step 18689417484575952207443 total_30 (by decide +kernel)

theorem total_32 : Encloses 32 133788960254990136783946820 :=
  enclose_step 17263349150062195419942 total_31 (by decide +kernel)

theorem total_33 : Encloses 33 133804945347364397375147673 :=
  enclose_step 15985092374260591200853 total_32 (by decide +kernel)

theorem total_34 : Encloses 34 133819780865110289143087002 :=
  enclose_step 14835517745891767939329 total_33 (by decide +kernel)

theorem total_35 : Encloses 35 133833579301922183291291240 :=
  enclose_step 13798436811894148204238 total_34 (by decide +kernel)


theorem zeta_interval :
    1.34148725725091717975 ≤ zeta (5/2) ∧ zeta (5/2) ≤ 1.34148725725091717976 := by
  rw [zeta_five, ← term_summable.sum_add_tsum_nat_add 35]
  have h := total_35
  unfold Encloses at h
  have he : √(36:ℝ) = 6 := by norm_num
  have ht := zeta_tail
  unfold primitive lower upper at ht
  rw [he] at ht
  constructor <;> linarith only [h.1, h.2, ht.1, ht.2]

end Dyson.Thermal
