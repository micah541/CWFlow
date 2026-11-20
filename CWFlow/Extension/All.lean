import CWFlow.Extension.EnergyBound
import CWFlow.Extension.ChartSup
import CWFlow.Extension.ImmPot
import CWFlow.Extension.Rescale
import CWFlow.Interp.ClosureExt
import CWFlow.Interp.SupBall
import CWFlow.Extension.GraphTower
import CWFlow.Extension.Persist
import CWFlow.Extension.TimeGraphUnif
import CWFlow.Interp.OdeTower
import CWFlow.Extension.LimitChart
import CWFlow.Extension.FlowBridge
import CWFlow.Extension.LimitM
import CWFlow.Extension.FlowClosed
import CWFlow.Flow.ExtensionTheorem
import CWFlow.Flow.MaximalFlow

/-!
# Build aggregator for the extension theorem (tier 1)

Imports every module under `CWFlow/Extension/` and `CWFlow/Interp/` that no other module imports, so that
`lake build CWFlow.Extension.All` builds all of them. It is deliberately not imported by the root `CWFlow.lean`.
Update the import list when new leaf modules are added.
-/
