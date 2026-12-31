# Erase only after checking. Keep a null argument slot for erased inputs:
# a polymorphic callee must have the same arity at every instantiation.
function Test-Erased($type, $scope) {
    $head = Get-Head $type
    while ($head.Kind -eq 'Pi') {
        $scope = Add-Local $scope $head.Data $head.Kids[0]
        $head = Get-Head $head.Kids[1]
    }
    $head.Kind -eq 'Sort' -or (Get-Sort $head $scope) -eq 0
}

function ConvertTo-Runtime($term, $scope, $type = $null) {
    $type ??= Get-TermType $term $scope
    if (Test-Erased $type $scope) { return $erased }
    $parts = $term.Kids
    switch ($term.Kind) {
        Var { $term }
        Const {
            $sym = $term.Data
            if (!$code[$sym]) {
                $decl = $world[$sym]
                if ($decl.Kind -eq 'Def') {
                    $code[$sym] = ConvertTo-Runtime $decl.Body @{} $decl.Type
                } else {
                    $binders = (Get-Telescope $decl.Type).Binders
                    $fields = @(foreach ($field in ($binders | Select-Object -Skip $decl.Offset)) {
                        $field.Variable
                    })
                    $pack = New-Node Pack $decl $fields
                    $code[$sym] = New-Abstraction Lam $binders $pack
                }
            }
            $term
        }
        Lam {
            $locals = Add-Local $scope $term.Data $parts[0]
            $body = ConvertTo-Runtime $parts[1] $locals
            New-Node Lam $term.Data @($erased, $body)
        }
        Let {
            $domain = Get-TermType $parts[0] $scope
            $value = ConvertTo-Runtime $parts[0] $scope $domain
            $locals = Add-Local $scope $term.Data $domain
            $definitions = $definitions.Clone()
            $definitions[$term.Data] = Get-Value $parts[0]
            $body = ConvertTo-Runtime $parts[1] $locals
            New-Node Let $term.Data @($value, $body)
        }
        App {
            $fn = ConvertTo-Runtime $parts[0] $scope
            $arg = ConvertTo-Runtime $parts[1] $scope
            New-Node App $null @($fn, $arg)
        }
        Elim {
            $family = $world[$term.Data.Family]
            if (!$family.Sort) {
                # Only empty and fieldless singleton proofs can eliminate into data.
                if (!$family.Constructors.Length) { return New-Node Unreachable $null }
                return ConvertTo-Runtime $parts[2] $scope
            }
            $major = ConvertTo-Runtime $parts[0] $scope
            $branches = @(foreach ($branch in ($parts | Select-Object -Skip 2)) {
                ConvertTo-Runtime $branch $scope
            })
            New-Node Elim $term.Data (@($major, $erased) + $branches)
        }
    }
}
