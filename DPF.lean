import DPF.BitKeys
import DPF.FixedTime
import DPF.TimeSingle
import DPF.Main

/-!
# Subpolynomial keys for honest-majority DPFs

* Single tree: DPF.Direct.subpolynomial.
* Many trees: DPF.RS.subpolynomial.
* 49 percent corruption: DPF.FortyNine.family and DPF.FortyNine.bitKeys.
* Polynomial online time: DPF.Time.single and DPF.Time.fixedFamily.
* Alternative with an explicit curve hypothesis: DPF.Main.subpolynomial.

Import DPF.BitKeys alone to check the main result without the curve route.
-/
