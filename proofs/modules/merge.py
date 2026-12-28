import re,subprocess,time,resource
files=['Aheui','Basic','Dup','Lower','C1','C2','C3','C4','C5','C6','C7','C8','C9','K1','K2','K3','K4','D1','D2','E3','E4','E5','F3','F4','F5','F6','F7','F8','G7','G8']
title={'Aheui':'1. 의미론과 문제 명세','Basic':'2-1. 하한: 공통 보조정리','Dup':'2-2. 하한: ㅃ(중복)이 필요하다','Lower':'2-3. 하한: 6자, 7자, 8자','C1':'3-1. 실례: 격자에서 흐름도로','C2':'3-2. 실례: 추상 기계','C3':'3-3. 실례: 입력 해석과 정렬','C4':'3-4. 실례: 본 증명','C5':'4-1. 같은 흐름도를 구현하는 코드들','C6':'4-2. 유한 탐색과 그 완전성','C7':'4-3. 이동표와 커널 계산','C8':'4-4. 원시 코드에서 유한 탐색으로','C9':'4-5. 글자 수 세기와 결론','K1':'5-1. 결정 나무의 격자 배치','K2':'5-2. 결정 나무 전체의 코드','K3':'5-3. 7가지 명령으로 정렬하기','K4':'5-4. 6가지 명령으로 정렬하기, 최솟값','D1':'6-1. 크기를 옛 방식으로 세는 판','D2':'6-2. 추상 실행에서 실제 실행으로','E3':'6-3. 코드 2: 흐름도','E4':'6-4. 코드 2: 읽기','E5':'6-5. 코드 2: 고르기, 출력, 전체','F3':'6-6. 코드 3: 흐름도','F4':'6-7. 코드 3: 정당성','F5':'6-8. 코드 4: 흐름도','F6':'6-9. 코드 4: 정당성','F7':'6-10. 코드 5: 흐름도','F8':'6-11. 코드 5: 정당성','G7':'6-12. 코드 6: 흐름도','G8':'6-13. 코드 6: 정당성'}
hdr='''/-
  아희로 수 정렬하기(BOJ 2750) — 상한과 하한의 형식 증명

  Lean 4.28.0, 외부 라이브러리 없음.  확인:  lean AheuiSort.lean
  (1분 남짓, 메모리 약 2 GB. 끝에 각 정리가 쓰는 공리가 출력된다. sorry 와 native_decide 는 쓰지 않는다.)

  주요 정리
    lower6, lower7, lower8   모든 풀이에 대한 글자 수 하한 (6 / 밯 없이 7 / 밯 없이 망을 쓰면 8)
    code23_solves            코드 1 (한글 23자 + 줄바꿈 2개) 이 모든 유효한 입력을 정렬한다
    code23_exit              … 정확히 정답만 출력하고 종료 코드 0 으로 끝난다
    codeB_both               코드 2 (한글 23자 + 줄바꿈 2개) 는 크기를 옛 방식으로 세는 판(1.2.2-24)에서도 옳다
    codeC_both               코드 3 (한글 24자 + 줄바꿈 2개) 도 두 판에서 모두 옳다
    code22_both              코드 4 (한글 22자 + 줄바꿈 2개) 도 두 판에서 모두 옳다
    code21_exit              코드 5 (한글 21자 + 줄바꿈 4개 + 빈칸 2개) 는 명세대로 세는 기계에서 옳다
    code21b_exit             코드 6 (한글 21자 + 줄바꿈 4개 + 빈칸 3개) 도 명세대로 세는 기계에서 옳다
    flow_exact               코드 1 과 같은 흐름도를 구현하고 글자를 겸용하지 않는 코드의 최소 길이 = 25
    kinds_exact6             필요한 명령 종류 수의 최솟값 = 6
    kinds_exact7             밯 을 쓰지 않을 때의 최솟값 = 7
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
'''
out=[hdr]
for f in files:
    s=open(f'/home/claude/lean/{f}.lean').read()
    s=re.sub(r'^import .*\n','',s,flags=re.M); s=re.sub(r'^#print axioms.*\n?','',s,flags=re.M); s=re.sub(r'^#eval.*\n?','',s,flags=re.M)
    out.append(f'\n/- ════════ {title[f]} ════════ -/\n\n'+s.strip()+'\n')
out.append('\n/- ════════ 각 정리가 쓰는 공리 ════════ -/\n'+''.join(f'#print axioms Aheui.{t}\n' for t in ['lower6','lower7','lower8','code23_solves','code23_exit','codeB_both','codeB_solves','codeC_both','codeC_solves','code22_both','code22_solves','code21_exit','code21_solves','code21b_exit','code21b_solves','flow_exact','kinds_exact6','kinds_exact7']))
open('/home/claude/out/AheuiSort.lean','w').write('\n'.join(out))
t=time.time()
p=subprocess.run(['/home/claude/lean/tc/bin/lean','/home/claude/out/AheuiSort.lean'],capture_output=True,text=True,timeout=550)
print('exit',p.returncode,round(time.time()-t,1),'s','rss MB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss//1024); print(p.stdout[:3500]); print(p.stderr[:500])
